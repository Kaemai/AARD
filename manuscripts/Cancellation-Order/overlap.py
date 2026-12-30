"""Exact comparison of products VJ = JU. See Cancellation-Order.tex.

A layer is [A_1, ..., A_n] representing zI + sum_j x_j A_j.
A matrix is a dictionary from zero-based (row, column) to scalars.
Use p = 0 for Q or a prime modulus for F_p. Widths may differ.
"""
from collections import defaultdict
from fractions import Fraction


def red(x, p):
    if not p:
        return x
    if isinstance(x, Fraction):
        return (x.numerator * pow(x.denominator, -1, p)) % p
    return x % p


def inv(c, p):
    return pow(c, -1, p) if p else 1 / Fraction(c)


def add(row, key, value, p):
    value = red(row.get(key, 0) + value, p)
    if value:
        row[key] = value
    else:
        row.pop(key, None)


def ax(Y, c, X, p):
    """Y += c X."""
    if c:
        for key, x in X.items():
            add(Y, key, c * x, p)


def mul(A, B, p):
    out = {}
    for (i, j), a in A.items():
        for (k, l), b in B.items():
            if j == k:
                add(out, (i, l), a * b, p)
    return out


def eye(w):
    return {(i, i): 1 for i in range(w)}


def basis(rows, p):
    pivots = {}
    for row in rows:
        R = row.copy()
        while R:
            j = min(R)
            if j in pivots:
                ax(R, -R[j], pivots[j], p)
            else:
                pivots[j] = {}
                ax(pivots[j], inv(R[j], p), R, p)
                break
    return pivots


def null(pivots, n, p):
    for free in range(n):
        if free not in pivots:
            v = {free: 1}
            for k in sorted(pivots, reverse=True):
                add(v, k, -sum(a * v.get(i, 0) for i, a in pivots[k].items()), p)
            yield v


def charpoly(A, w, p):
    """det(zI + A), ascending coefficients, by a Schur complement at infinity."""
    if w == 0:
        return [1]
    r = w - 1
    D = {(i, j): x for (i, j), x in A.items() if i < r and j < r}
    c = charpoly(D, r, p)
    out = [0] + c
    for i, x in enumerate(c):
        out[i] += x * A.get((r, r), 0)
    # Polynomial part of det(zI+D) times the last-row/last-column response.
    u = [A.get((i, r), 0) for i in range(r)]
    for j in range(r):
        moment = sum(A.get((r, i), 0) * t for i, t in enumerate(u))
        for i in range(j + 1, r + 1):
            out[i - j - 1] -= moment * c[i]
        v = [0] * r
        for (a, b), x in D.items():
            v[a] -= x * u[b]
        u = [red(x, p) for x in v]
    return [red(x, p) for x in out]


def evaluate(layer, a, p):
    R = {}
    for M, c in zip(layer, a, strict=True):
        ax(R, c, M, p)
    return R


def prod(f, g, p):
    h = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            h[i + j] += x * y
    return [red(x, p) for x in h]


def gcd_deg(f, g, p):
    while g:
        h = f.copy()
        v = inv(g[-1], p)
        while len(h) >= len(g):
            y = h[-1] * v
            for i in range(1, len(g) + 1):
                h[-i] = red(h[-i] - g[-i] * y, p)
            while h and not h[-1]:
                h.pop()
        if h and not p:
            h = [Fraction(x) / h[-1] for x in h]
        f, g = g, h
    return len(f) - 1


def overlap(V, U, a, left, right, p):
    prefixes, suffixes = [[1]], [[1]]
    for A, B in zip(V, reversed(U), strict=True):
        prefixes.append(prod(prefixes[-1], charpoly(evaluate(A, a, p), left, p), p))
        suffixes.append(prod(suffixes[-1], charpoly(evaluate(B, a, p), right, p), p))
    return [gcd_deg(g, h, p) for g, h in zip(prefixes, reversed(suffixes))]


def jets(F, a, w, p, H):
    """Coefficients at (sorted perturbation indices, power of z)."""
    P = {((), 0): eye(w)}
    for layer in F:
        M = evaluate(layer, a, p)
        active = [(j, X) for j, X in enumerate(layer) if X]
        T = defaultdict(dict)
        for (b, i), R in P.items():
            ax(T[b, i + 1], 1, R, p)
            ax(T[b, i], 1, mul(R, M, p), p)
            if len(b) < H:
                for j, X in active:
                    ax(T[tuple(sorted(b + (j,))), i], 1, mul(R, X, p), p)
        P = {k: R for k, R in T.items() if R}
    return P


def equations(V, U, left, p, right=None):
    """Scalar linear equations from each coefficient of VJ - JU."""
    if right is None:
        right = left
    for m in set(V) | set(U):
        E = defaultdict(dict)
        for (i, k), x in V.get(m, {}).items():
            for j in range(right):
                add(E[i, j], k * right + j, x, p)
        for (k, j), x in U.get(m, {}).items():
            for i in range(left):
                add(E[i, j], i * right + k, -x, p)
        yield from E.values()


def solve(V, U, a, w, p=0, cap=None, *, right=None):
    """Return a basis of constant intertwiners or None in 'solutions' above cap.

    V has width w. U has width right, defaulting to w. Each solution is
    indexed in row-major order. An empty basis means that only J=0 works.
    """
    if right is None:
        right = w
    if not V or len(V) != len(U) or min(w, right) < 1:
        raise ValueError("expected positive widths and equal positive lengths")
    if p != 0 and p < 2:
        raise ValueError("use zero or a prime modulus")
    for F, width in ((V, w), (U, right)):
        for layer in F:
            if len(layer) != len(a):
                raise ValueError("anchor and variable counts differ")
            for A in layer:
                for (i, j), x in A.items():
                    if not (0 <= i < width and 0 <= j < width):
                        raise ValueError("matrix index outside width")
                    if not isinstance(x, (int, Fraction)):
                        raise TypeError("expected exact integer or Fraction entries")
    if any(not isinstance(x, (int, Fraction)) for x in a):
        raise TypeError("expected exact integer or Fraction coordinates")
    r = overlap(V, U, a, w, right, p)
    H = min(len(V), (1 + max(r)) ** 2)
    if cap is not None and H > cap:
        return dict(overlap=r, order=H, solutions=None)
    M = jets(V, a, w, p, H)
    N = jets(U, a, right, p, H)
    E = basis(equations(M, N, w, p, right), p)
    return dict(overlap=r, order=H, solutions=list(null(E, w * right, p)),
                rows=E, terms=(len(M), len(N)))
