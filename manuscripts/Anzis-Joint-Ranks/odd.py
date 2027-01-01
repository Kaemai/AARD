"""Terminal singleton, all q >= 3. Run next to simple.py using Python 3.10+.

A polynomial is a tuple of its coefficients in ascending powers of q-3.
Every transition weight is coefficientwise nonnegative after aggregation.
"""
from functools import cache
from itertools import product, zip_longest
from simple import states, update


class Poly(tuple):
    def __add__(a, b):
        return Poly(x + y for x, y in zip_longest(a, poly(b), fillvalue=0))
    __radd__ = __add__
    def __neg__(a):
        return Poly(-x for x in a)
    def __sub__(a, b):
        return a + (-b)
    def __rsub__(a, b):
        return -a + b
    def __mul__(a, b):
        b = poly(b)
        c = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        return Poly(c)
    __rmul__ = __mul__
    def __pow__(a, n):
        assert n >= 0
        p = poly(1)
        for _ in range(n):
            p *= a
        return p


def poly(x):
    return x if type(x) is Poly else Poly([x])


def lower(values):
    return Poly(map(min, zip_longest(*values, fillvalue=0)))


q = Poly([3, 1])


def pat(u, v, e):
    return (u == v, u == e, v == e)


types = {pat(u, v, e): (u, v, e) for u, v, e in product(range(3), repeat=3)}
assert len(types) == 5


@cache
def table(flags, typ, d):
    """Count matrices of trace zero (d=0) or a specified nonzero trace (d=1)."""
    u, v, e = types[typ]
    old = {u, v, e}
    n = len(old)
    a, b = [i for i, active in enumerate(flags) if active]
    p, r = [i for i, active in enumerate(flags) if not active]
    out = {}

    def put(i, j, x, y, w):
        key = tuple(sorted((i, j))), pat(x, y, e)
        out[key] = out.get(key, poly(0)) + w

    if p < r < a:                             # PPAA
        put(p, r, u, v, q**3)
    elif p < a < r < b:                      # PAPA
        put(p, r, u, v, q**2)
        put(p, a, u, v, q**3 - q**2)
    elif a < p < r < b or p < a < b < r:     # APPA or PAAP
        put(p, r, u, v, q)
        for x in old | {3}:
            w = q*(q-1)*(1 if x < 3 else q+1-n)
            if a < p:
                put(a, p if x != v else r, u, x, w)
            else:
                put(p, a if x != u else b, x, v, w)
    else:                                     # AAPP or APAP
        if not d:
            put(p, r, u, v, 1)
        # Labels 3 and 4 stand for distinct new lines in order of appearance.
        for x, y in product(old | {3, 4}, repeat=2):
            if x == 4 or y == 4 and x != 3:
                continue
            weight = q+1-n if x == 3 or y == 3 else poly(1)
            if y == 4:
                weight *= q-n
            # Rank one, kernel x, image y.
            count = q-1 if x == y and not d else poly(int(x != y and d))
            i = a if x != u else b
            j = p if y != v else r
            if b < p:
                put(i, j, x, y, weight * count)
            elif x == u and y == v:
                put(p, r, u, v, weight * count)
            elif x == u or y == v:
                put(i, j, u, v, weight * count)
            else:
                put(i, j, x, y, weight * count)
            # Rank two, x=Z^(-1)v, y=Zu.
            if x != u and y != v:
                zeros = int(x == y) + int(u == v)
                count = [q-1-d, (q-1)*d, (q-1)**2*(1-d)][zeros]
                put(a, b if b < p else p, x, y, weight*count)
            if x == u and y == v:
                put(a, b, u, v, q*(q-1-d) if u == v else (q-1)**2)
    assert not any(sum(out.values(), poly(0)) - q**3)
    assert all(min(w) >= 0 for w in out.values())
    return out


@cache
def F(st, typ, h):
    """Lower numerator with denominator q^(3h+1)."""
    if st[0][0] < -3-2*h or st[-1][0] > 4+2*h:
        return poly(0)
    if h == 0:
        if st[0][0] > 0 or st[1][0] < 1:
            return poly(0)
        return q-1 if st[0][1] else q*(1-int(typ[2]))
    flags = tuple(a for _, a in st)
    values = []
    for d in [0, 1]:
        law = table(flags, typ, d)
        values.append(sum((m*F(update(st, pivot), tp, h-1)
                           for (pivot, tp), m in law.items()), poly(0)))
    return lower(values)


def compare(num, den, n):
    bn = poly(1)
    for i in range(1, n+1):
        bn *= q**i - 1
    w = num*q**(n*(n+1)//2) - den*bn
    assert min(w) >= 0 and w[0] > 0
    print(f"Strictly above B_{n}. Constant coefficient of difference "
          f"after clearing denominators = {w[0]}.")


def initial(u):
    s = ((0, 1), (1, 1), (2, 0), (3, 0))
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)]
    weights = [q**3-q**2, (q-1)**2, q-1, q-1, poly(1)]
    assert sum(weights, poly(0)) == q**3
    out = poly(0)
    for pivot, weight in zip(pairs, weights):
        out += lower([F(update(s, pivot), typ, u-1) for typ in types]) * weight
    print(f"u={u}.", end=" ")
    compare(out, q**(3*u+1), min(5,2*u+1))


def verify(h, b, tail):
    values = [F(st, typ, h) for st in states(b) for typ in types]
    num = lower(values)
    den = q**(3*h+1)
    if tail:
        num *= q**b * (q-1) - 2
        den *= q**b * (q-1)
    print(f"h={h}, delta={b}, states={len(values)}, tail={tail}.", end=" ")
    compare(num, den, 5)


if __name__ == "__main__":
    for u in range(1, 5):
        initial(u)
    for h in range(4, 7):
        verify(h, 2, False)
    verify(7, 9, True)
