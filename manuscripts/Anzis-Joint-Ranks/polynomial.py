"""Repeated pairs, q >= 3. All computations are in Z[q-3].
The tuple elements are coefficients in ascending order. See the section on the polynomial certificate.
"""
from functools import cache
from itertools import product
from odd import poly, lower, q

ZERO = poly(0)


@cache
def rules(x):
    # Labels 0,1 active and 2,3 passive. Deficits decrease within each pair.
    order = tuple(sorted((2, 3, 0, 1), key=lambda i: -x[i]))
    out = []
    for d in (0, 1):  # Indicator of nonzero prescribed trace.
        z = 1-d
        p = q**3 - q*q - q*d
        for y in (1, 0 if d else q):  # Distinct lines first, then coincident.
            f = q-y

            def add(*weights):
                counts = {}
                for i, j, w in weights:
                    active = sorted([x[l] for l in range(4) if l not in (i, j)],
                                    reverse=True)
                    passive = sorted([x[i]-1, x[j]-1], reverse=True)
                    state = tuple(active+passive)
                    counts[state] = counts.get(state, ZERO) + poly(w)
                assert sum(counts.values(), ZERO) == q**3
                assert all(min(w) >= 0 for w in counts.values())
                if counts not in out:
                    out.append(counts)

            if order == (0, 1, 2, 3):
                add((0, 1, p), (0, 2, q**3-q-p-f), (0, 3, f),
                    (1, 2, f), (1, 3, y-z), (2, 3, z))
            elif order == (0, 2, 1, 3):
                add((0, 2, q**3-q*q), (0, 1, q*q-q-f),
                    (0, 3, f), (1, 2, f), (2, 3, y))
            elif order == (0, 2, 3, 1):
                add((0, 2, q**3-q*q), (0, 3, q*q-q), (2, 3, q))
            elif order == (2, 0, 1, 3):
                add((0, 2, q**3-q*q), (1, 2, q*q-q), (2, 3, q))
            elif order == (2, 0, 3, 1):
                add((0, 2, q**3-q*q), (2, 3, q*q))
            else:
                assert order == (2, 3, 0, 1)
                add((2, 3, q**3))
    return out


@cache
def F(x, n):
    """Lower numerator, denominator q^(3n)."""
    if min(x) < 0 or max(x) > n:
        return ZERO
    if n == 0:
        return poly(1)
    if n == 3:
        basic = q**9 - q**8 - q**7
        if x == (2, 2, 1, 1):
            return basic + 2*q**4
        if x == (2, 1, 2, 1):
            return basic + q**5
    return lower([sum((w*F(y, n-1) for y, w in a.items()), ZERO)
                  for a in rules(x)])


def initial(r):
    i = r//2
    if r % 2 == 0:
        return F((i, i, i, i), r)
    return ((q**3-q**2)*F((i, i, i, i), r-1)
            + (q**2-1)*F((i+1, i, i, i-1), r-1)
            + F((i+1, i+1, i-1, i-1), r-1))


def report(label, p):
    assert min(p) >= 0 and p[0] > 0
    print(label, len(p), sum(x > 0 for x in p), p[0])


if __name__ == "__main__":
    P = poly(1)
    for i in range(1, 7):
        P *= q**i - 1
    print("case coefficients positive constant")
    for r in range(5, 12):
        report(r, initial(r)*q**21 - P*q**(3*r))
    S = [x for x in product(range(3, 9), repeat=4)
         if sum(x) == 22 and x[0] >= x[1] and x[2] >= x[3]]
    assert len(S) == 47
    V = lower([F(x, 11) for x in S])
    report("12+", V*(q**10*(q-1)-2)*q**21 - P*q**43*(q-1))
