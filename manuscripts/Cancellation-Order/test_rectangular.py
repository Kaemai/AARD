"""Rectangular maps. Count the full coefficient rank by a second elimination."""
from fractions import Fraction
from random import Random

from overlap import add, mul, red, solve
from test_overlap import brute


def dense_rank(columns, p):
    # Columns are images of matrix units under J -> VJ-JU.
    pivots = {}
    for col in columns:
        v = col[:]
        for i in range(len(v)):
            if not v[i]:
                continue
            if i in pivots:
                a = v[i]
                v = [red(x - a * y, p) for x, y in zip(v, pivots[i])]
            else:
                inv = pow(v[i], -1, p) if p else 1 / Fraction(v[i])
                pivots[i] = [red(x * inv, p) for x in v]
                break
    return len(pivots)


def check(V, U, a, l, r, p):
    ans = solve(V, U, a, l, p, right=r)
    A, B = brute(V, l, p), brute(U, r, p)
    keys = sorted(set(A) | set(B))

    def image(J):
        out = []
        for m in keys:
            P, Q = mul(A.get(m, {}), J, p), mul(J, B.get(m, {}), p)
            out.extend(red(P.get((i, j), 0) - Q.get((i, j), 0), p)
                       for i in range(l) for j in range(r))
        return out

    cols = [image({(i, j): 1}) for i in range(l) for j in range(r)]
    sols = ans['solutions']
    assert len(sols) == l * r - dense_rank(cols, p)
    assert len(sols) == dense_rank([[s.get(i, 0) for i in range(l*r)] for s in sols], p)
    for s in sols:
        assert not any(image({divmod(k, r): x for k, x in s.items()}))
    return len(sols)


def run(p):
    rng = Random(924)
    for case in range(12):
        U, V = [], []
        for i in range(5):
            small = [{(j, k): rng.randrange(-2, 3) for j in range(2)
                      for k in range(2)} for x in range(2)]
            U.append(small)
            large = [M.copy() for M in small]
            for M in large:
                for j in range(3):
                    M[j, 2] = rng.randrange(-3, 4)
                if case % 2:
                    M[2, 0] = 1
            V.append(large)
        a = [rng.randint(0, 3), rng.randint(0, 3)]
        dim = check(V, U, a, 3, 2, p)
        if case % 2 == 0:
            assert dim >= 1
        tr = lambda F: [[{(j, i): x for (i, j), x in M.items()}
                         for M in layer] for layer in reversed(F)]
        assert check(tr(U), tr(V), a, 2, 3, p) == dim
    print("field", p, "24 rectangular comparisons passed")


if __name__ == "__main__":
    for p in (0, 2, 3, 5, 101):
        run(p)
