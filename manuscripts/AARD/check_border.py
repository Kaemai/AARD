"""Exact small-field checks for the variable border and flag propositions.

Python 3.8+, standard library. Run directly. All vector spaces are over prime
fields. Tests use integer counts, multiplying each identity by the common
sample size. The map data for the flag test are restrictions to K = ker P.
"""
from collections import Counter
from fractions import Fraction
from itertools import product


def vectors(q, n):
    return list(product(range(q), repeat=n))


def dot(v, w):
    return sum(a * b for a, b in zip(v, w))


def apply(matrix, v, q):
    return tuple(dot(row, v) % q for row in matrix)


def rank(matrix, q):
    """Row reduction of a square matrix, without changing the argument."""
    rows = list(matrix)
    h = 0
    for j in range(len(rows)):
        piv = next((i for i in range(h, len(rows)) if rows[i][j]), None)
        if piv is None:
            continue
        rows[h], rows[piv] = rows[piv], rows[h]
        inv = pow(rows[h][j], -1, q)
        for i in range(h + 1, len(rows)):
            u = rows[i][j] * inv
            if u:
                rows[i] = tuple((v-u*w) % q for v, w in zip(rows[i], rows[h]))
        h += 1
    return h


def cores(q, d, omega):
    """Each upper triangle produces one X with X minus its transpose fixed."""
    for values in product(range(q), repeat=d*(d+1)//2):
        it = iter(values)
        x = [[0]*d for _ in range(d)]
        for j in range(d):
            for k in range(j, d):
                x[j][k] = next(it)
                x[k][j] = (x[j][k] - omega[j][k]) % q
        yield tuple(map(tuple, x))


def alternating(q, d):
    for values in product(range(q), repeat=d*(d-1)//2):
        it = iter(values)
        a = [[0]*d for _ in range(d)]
        for j in range(d):
            for k in range(j+1, d):
                a[j][k] = next(it)
                a[k][j] = -a[j][k] % q
        yield a


def check_border(q, d):
    vlist = vectors(q, d)
    zero = vlist[0]
    lines = [v for v in vlist[1:] if next(x for x in v if x) == 1]
    nc = q**(d*(d+1)//2)
    n_tied = nc*q**(d+1)
    n_ind = nc*q**(2*d+1)
    comparisons = matrices = 0
    signs = Counter()
    for omega in alternating(q, d):
        radical = [v for v in lines if apply(omega, v, q) == zero]
        line_counts = Counter()
        independent = 0
        tied, correction = Counter(), Counter()
        for x in cores(q, d, omega):
            # Four deterministic offsets, including a nonlinear one.
            offsets = (zero, (1,)+(0,)*(d-1),
                       tuple((1+x[0][j]+x[j][j]) % q for j in range(d)),
                       tuple((x[0][j]*x[j][j]+x[j][0]) % q for j in range(d)))
            for v in radical:
                if apply(x, v, q) == zero:
                    line_counts[v] += 1
                    if rank(x, q) == d-1:
                        for j, f in enumerate(offsets):
                            correction[j] += q*(dot(v, f) % q == 0) - 1
            for y in vlist:
                top = tuple(row+(c,) for row, c in zip(x, y))
                for s in range(q):
                    for w in vlist:
                        independent += rank(top+(w+(s,),), q) == d+1
                    for j, f in enumerate(offsets):
                        bottom = tuple((c+b) % q for c, b in zip(y, f))+(s,)
                        tied[j] += rank(top+(bottom,), q) == d+1
        assert all(line_counts[v] == nc//q**d for v in radical)
        for j in range(4):
            # The conditional sample size given Xv=0 is nc / q^d.
            predicted = Fraction(independent, n_ind) + Fraction(
                correction[j], q**(d+2) * (nc//q**d))
            assert predicted == Fraction(tied[j], n_tied), (q, d, omega, j)
            signs[(correction[j] > 0) - (correction[j] < 0)] += 1
        comparisons += 4
        matrices += n_ind + 4*n_tied
    print("Border q=%d d=%d: %d identities, %d bordered matrices" %
          (q, d, comparisons, matrices))
    return comparisons, matrices, signs


def spaces(q, n, domain):
    """Generate every subspace, retaining one basis for each."""
    zero_space = frozenset([domain[0]])
    bases = {zero_space: ()}
    stack = [zero_space]
    while stack:
        x = stack.pop()
        for v in domain:
            if v in x:
                continue
            span = frozenset(tuple((a+c*b) % q for a, b in zip(w, v))
                             for w in x for c in range(q))
            if span not in bases:
                bases[span] = bases[x]+(v,)
                stack.append(span)
    return bases


def check_flag(q, n, r, exhaustive):
    domain = vectors(q, n)
    target = vectors(q, r)
    zero = target[0]
    bases = spaces(q, n, domain)
    dim = {x: len(b) for x, b in bases.items()}
    # Record intersections with a fixed complete coordinate flag.
    flag = [frozenset(v for v in domain if not any(v[j:])) for j in range(1,n)]
    signature = {x: (dim[x],) + tuple(dim[x & j] for j in flag) for x in bases}
    mu = [(-1)**j*q**(j*(j-1)//2) for j in range(n+1)]
    upper = {y: [(x, mu[dim[x]-dim[y]]) for x in bases if y <= x] for y in bases}
    # A precomputed truth table for each S is independent of both maps.
    samples = [{v: tuple(-w % q for w in apply(s, v, q)) for v in target}
               for s in cores(q, r, [zero]*r)]
    total = len(samples)
    if exhaustive:
        matrices = list(product(domain, repeat=r))
        assert len(matrices) == len(set(matrices))
        pairs = product(matrices, repeat=2)
    else:
        # Deterministic higher-dimensional maps with full and deficient images.
        rows = [tuple(int(j == k) for j in range(n)) for k in range(n)]
        matrices = [tuple(rows[:r]), tuple(rows[1:r]+[rows[0]]), tuple(rows[:r-1]+[domain[0]]),
                    tuple(reversed(rows[:r])), (domain[-1],)*r]
        assert len(matrices) == len(set(matrices))
        pairs = product(matrices, repeat=2)
    observed_signatures = set()
    counts = Counter()
    for p, f in pairs:
        pi = {v: apply(p, v, q) for v in domain}
        f0 = {v: apply(f, v, q) for v in domain}
        # Directly enumerate every S, testing each vector in K.
        truth = Counter(frozenset(v for v in domain if s[pi[v]] == f0[v])
                        for s in samples)
        contain = {}
        for x, basis in bases.items():
            if any(pi[v] == zero and f0[v] != zero for v in x):
                counts['descent'] += 1
                contain[x] = 0
            elif any((dot(pi[v], f0[w])-dot(pi[w], f0[v])) % q
                     for i, v in enumerate(basis) for w in basis[:i]):
                counts['symmetry'] += 1
                contain[x] = 0
            else:
                image_size = len({pi[v] for v in x})
                u = next(i for i in range(r+1) if q**i == image_size)
                contain[x] = total // q**(r*u-u*(u-1)//2)
        via_flag, via_direct = Counter(), Counter()
        for y in bases:
            mass = sum(sign*contain[x] for x, sign in upper[y])
            assert mass == truth[y], (q, p, f, y, mass, truth[y])
            via_flag[signature[y]] += mass
        for y, mass in truth.items():
            via_direct[signature[y]] += mass
            observed_signatures.add(signature[y])
        assert all(via_flag[h] == via_direct[h] for h in set(signature.values()))
        counts['pairs'] += 1
    assert any(0 < h[-1] < h[0] < n for h in observed_signatures) or n == 2
    assert counts['descent'] and counts['symmetry']
    mode = 'all' if exhaustive else 'selected'
    print("Flag q=%d dim K=%d r=%d: %d %s map pairs, %d symmetric matrices each,"
          " %d kernel subspaces each, %d observed joint values" %
          (q, n, r, counts['pairs'], mode, total, len(bases), len(observed_signatures)))
    return counts['pairs'], counts['pairs']*total, counts['pairs']*len(bases)


if __name__ == '__main__':
    border = [check_border(q, d) for q, d in [(2, 1), (2, 2), (2, 3), (3, 2)]]
    signs = sum((row[2] for row in border), Counter())
    print("Border totals: %d identities, %d matrix evaluations." %
          (sum(row[0] for row in border), sum(row[1] for row in border)))
    print("Correction signs: %d negative, %d zero, %d positive." %
          (signs[-1], signs[0], signs[1]))
    flag_results = [check_flag(*case) for case in
                    [(2, 3, 2, True), (3, 2, 2, True), (2, 4, 3, False), (3, 3, 3, False)]]
    print("Flag totals: %d joint laws, %d symmetric assignments, %d exact kernel masses." %
          tuple(map(sum, zip(*flag_results))))
    print("Every equality passed.")
