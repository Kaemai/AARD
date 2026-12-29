#!/usr/bin/env python3
"""Exact field law and deterministic calibration for the ordered feedback chain.

Requires Python 3.10+ and the two sibling modules check_feedback, check_drives.
No random choices. To print e.g. the u-only design over F9 in the same field
encoding as check_feedback, use
    for row in design(8, 8, Field(9), equal=False):
        print(*row, sep=",")
The functions also give a basis for the attainable span when it is smaller
than the formal response span. Then no base-field solution can test every
formal readout. Field tables here are for the examples, not part of the law.
"""
from check_feedback import Field, Network, require, rank, eliminate
from check_drives import Binary, function_rank


def ranks(m, h, q):
    """Return attainable dimensions for (equal input, u only), q a prime power."""
    require(m >= 3 and h >= 3 and q >= 2, (m, h, q))
    H, t = h - 1, q - 1
    d = min(H, t)
    e = (H - 1) % t == 0
    # Is there any admissible nonzero product? S excludes 1 and p^H = -1.
    empty = (q % 2 == 0 and H % t == 0) or (q == 3 and H % 2 == 1)
    if empty:
        return m, (m - 1) * d + (m - 3) * (1 - e)
    # On each fiber p, only the characters 1 and X can occur twice.
    # The table records when a proportional pair stays so over all S.
    if (q == 3 and H % 2 == 0) or (q == 5 and H % 4 == 2):
        loss = 1 + int(m == 3)
    elif q == 4 and H % 3 == 2:
        loss = 1
    else:
        loss = 0
    return m + 1, m * (d + 1) - loss


def full_single(h, q):
    """Uniform criterion for all m >= 3."""
    return q >= h and not (q == h and q % 2 == 0) and not (h == 3 and q <= 5)


def products(F, H, pool, second_pair):
    """Return at most two regular product values, and number of pairs split."""
    good = [p for p in pool if p != 1 and F.power(p, H) != F.neg[1]]
    if not good:
        return (), 0
    exponents = [H - 1, H - 2] if second_pair else [H - 1]
    # g_s(p) = (1-p)p^s. A constant ratio costs exactly one dimension.
    ratios = {p: tuple(F.mul[F.add[1][F.neg[p]]][F.power(p, s)]
                       for s in exponents) for p in good}
    active = [i for i in range(len(exponents))
              if len({r[i] for r in ratios.values()}) > 1]
    if not active:
        return (good[0],), 0
    # If two functions vary, a pair separates both. Given a,b separating
    # the first but tied on the second, compare a third value against both.
    for j, p in enumerate(good):
        for z in good[j+1:]:
            if all(ratios[p][i] != ratios[z][i] for i in active):
                return (p, z), len(active)
    raise AssertionError('no simultaneous separating pair')


def design(m, h, F, equal=False):
    """Explicit minimum number of settings spanning all regular responses."""
    require(m >= 3 and h >= 3, (m, h))
    H, t = h - 1, F.q - 1
    d, e = min(H, t), (H - 1) % t == 0
    # Over large fields, at most H+1 forbidden products and at most
    # H+(H-1) products tied with a chosen p for at least one ratio.
    pool = list(range(1, min(t, 3*H + 1) + 1))
    levels, split = products(F, H, pool, m == 3 or e)
    if equal:
        rows = [(0, 1) + (0,) * (m - 2)]
        rows += [(1,) * k + (0,) * (m-k) for k in range(1, m)]
        if levels:
            rows.append((1,) * (m - 1) + (levels[0],))
        return rows

    # P = 0. Process supports [1..i] in increasing i. Later monomials
    # vanish on earlier settings, yielding triangular blocks. At i=2 the
    # two arms share one monomial and one sample. The one-variable powers
    # 1..d are independent on d distinct nonzero arguments.
    vals = pool[:d]
    rows = [(1,) + (0,) * (m-1)]
    rows += [(a, 1) + (0,) * (m-2) for a in vals]
    rows += [(1, b) + (0,) * (m-2) for b in vals[1:]]
    for i in range(3, m):
        rows += [(1,) * (i-1) + (a,) + (0,) * (m-i) for a in vals]
        if not e:
            # Distinguish the prefix product from the monomial with the
            # same last exponent but earlier exponents H instead of 1.
            z = next(a for a in pool if F.power(a, H-1) != 1)
            rows.append((z,) + (1,) * (i-1) + (0,) * (m-i))
    if not levels:
        return rows

    # P = p. The independent torus coordinates are y2, P2,...,P_{m-1}=X.
    # The last d chain characters are the powers X^0,...,X^(d-1), in
    # some order. All other distinct characters are single coordinates.
    def gains(p, coords):
        y2 = coords[0]
        prefix = coords[1:] + [p]
        y1 = F.mul[prefix[0]][F.inv[y2]]
        return (y1, y2) + tuple(F.mul[b][F.inv[a]]
                                for a, b in zip(prefix, prefix[1:]))

    rows += [gains(levels[0], [1] * (m-2) + [a]) for a in vals]
    # y2 and P2 always appear. When e=1 so do P3,...,P_{m-1}.
    # Omit X, already evaluated with the univariate powers above.
    for i in range(m-2 if e else min(2, m-2)):
        coords = [1] * (m-1)
        coords[i] = vals[1]
        rows.append(gains(levels[0], coords))
    if split:
        # After subtracting the first-fiber multiples, the only two
        # possible extra characters are 1 and X. Both are nonzero here.
        rows += [gains(levels[1], [1] * (m-2) + [a]) for a in vals[:split]]
    return rows


def direct_check(net, equal):
    """Solve the original equations. Do not use any response formulas."""
    n, F = net.n, net.F
    points = design(net.m, net.h, F, equal)
    expected = ranks(net.m, net.h, F.q)[0 if equal else 1]
    case = (net.m, net.h, F.q, equal)
    require(len(set(points)) == len(points) == expected, ('design length', case))
    products_used, samples, zero_count = set(), [], 0
    for y in points:
        require(len(y) == net.m, ('setting length', case))
        p = 1
        for a in y:
            p = F.mul[p][a]
        if p:
            products_used.add(p)
        else:
            zero_count += 1
        # The network pencil carries a negative equal-input column.
        # Replace it directly by the required positive right side.
        rows = net.pencil(y)[:-1]
        for j in (0, 2):
            rows[j].pop(n, None)
        if y[0]:
            rows[0][n] = y[0]
        if equal and y[1]:
            rows[2][n] = y[1]
        _, det, ans = eliminate(rows, n, F, solve=True)
        require(det != 0 and ans is not None, ('singular', case, y))
        samples.append({k: v for k, v in enumerate(ans) if v})
    require(rank(samples, n, F) == expected, ('design dependent', case))
    require(len(products_used) <= (1 if equal else 2), ('levels', case))
    return len(samples), zero_count, sorted(products_used)


def main():
    orders = (2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 101)
    fields = [Binary(q) if q in (8, 16) else Field(q) for q in orders]
    print("Ordered feedback chain | exact field dimensions and deterministic settings")
    print("Fields:", *orders)
    print("m=h=8. Ranks verified by direct state solves. Product values use field codes.")
    print("  q   equal   u only   u only P=0   u only nonzero product levels")
    count = full = designs = solves = 0
    level_counts = [0, 0, 0]
    for F in fields:
        for m in range(3, 12):
            for h in range(3, 44):
                net = Network(m, h, F)
                predicted = ranks(m, h, F.q)
                # The independent upper and lower dimension check reduces
                # masked polynomial functions modulo y_i^q - y_i, without
                # using the product partition or the design construction.
                actual = tuple(function_rank(net, flag) for flag in (True, False))
                require(predicted == actual, ('function rank', m, h, F.q, actual))
                require((actual[1] == net.n) == full_single(h, F.q),
                        ('criterion', m, h, F.q))
                count += 1
                full += int(actual[1] == net.n)
                if (m <= 6 and h <= 12) or (m, h) in ((8, 8), (8, 9), (3, 43)):
                    eq, _, _ = direct_check(net, True)
                    one, zeros, levels = direct_check(net, False)
                    designs += 2
                    solves += eq + one
                    level_counts[len(levels)] += 1
                    if m == h == 8:
                        print(f"{F.q:3d} {eq:7d} {one:8d} {zeros:12d}   {levels}")
    print(f"Masked function comparisons: {count} triples, {2*count} dimensions")
    print(f"m=3..11, h=3..43, full single-input spans: {full} of {count}")
    print("Direct checks: m=3..6 and h=3..12, plus (8,8), (8,9), (3,43)")
    print(f"Independent designs verified: {designs}, original state solves: {solves}")
    print("Single-input designs using 0, 1, 2 nonzero product levels:", *level_counts)
    print("PASS")


if __name__ == '__main__':
    main()
