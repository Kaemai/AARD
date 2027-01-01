"""Directly replay all odd marked transition tables, including F4.
Compare their unmarked marginals to the separate even table.
"""
from odd import types, table, pat
from itertools import product
from collections import Counter
from polynomial import rules


def field(q):
    if q == 4:  # Binary coefficients with x^2 = x+1.
        def mul(x, y):
            z = (x if y & 1 else 0) ^ (2*x if y & 2 else 0)
            return z ^ (7 if z & 4 else 0)

        def add(x, y):
            return x ^ y

        return add, add, mul
    return (lambda x,y: (x+y) % q, lambda x,y: (x-y) % q, lambda x,y: x*y % q)


def brute(flags, typ, d, q):
    add, sub, mul = field(q)
    u, v, e = types[typ]

    def point(k):
        return (1, k) if k < q else (0, 1)

    def line(x):
        assert x != (0, 0)
        if x[0] == 0:
            return q
        return next(t for t in range(q) if mul(x[0], t) == x[1])

    def minus(x, y, s):
        return tuple(sub(xi, mul(s, yi)) for xi, yi in zip(x, y))

    out = Counter()
    for a, b, c in product(range(q), repeat=3):
        def mat(x):
            return (add(mul(a, x[0]), mul(b, x[1])),
                    add(mul(c, x[0]), mul(sub(d,a), x[1])))

        active = iter([point(u), point(q)])
        passive = iter([point(v), point(q)])
        piv, A, P, X = [], [], [], []
        for i, f in enumerate(flags):
            low = next(active) if f else (0, 0)
            z = mat(low) if f else next(passive)
            if z != (0, 0) and (not piv or len(piv)==1 and line(z)!=line(P[0])):
                piv.append(i)
                P.append(z)
                A.append(low)
            else:
                for coeff in product(range(q), repeat=len(piv)):
                    t, s = low, z
                    for ll, zz, a0 in zip(A, P, coeff):
                        t = minus(t, ll, a0)
                        s = minus(s, zz, a0)
                    if s == (0, 0):
                        X.append(t)
                        break
        out[tuple(piv), pat(line(X[0]), line(P[0]), e)] += 1
    return out


def val(p,q):
    return sum(v*(q-3)**i for i,v in enumerate(p))


for q in [3,4,5,7]:
    count = 0
    for flags in product([0,1],repeat=4):
        if sum(flags) != 2:
            continue
        # Distinct artificial deficits exercise this one pivot ordering.
        keys = [(4-i,i) for i in range(4)]
        x = tuple(d for f in (1,0) for d,i in keys if flags[i]==f)
        options = [Counter({y:val(w,q) for y,w in opt.items()}) for opt in rules(x)]
        checked = []
        for typ in types:
            for d in (0,1):
                weights = table(flags,typ,d)
                exact = brute(flags,typ,d,q)
                assert exact == Counter({k:val(p,q) for k,p in weights.items()})
                marginal = Counter()
                for (piv,new),w in exact.items():
                    key = tuple([a for a,i in keys if i not in piv]
                                + [a-1 for a,i in keys if i in piv])
                    marginal[key] += w
                assert marginal in options
                checked.append(marginal)
                count += 1
        assert all(option in checked for option in options)
    print(f"q={q}: {count} marked transitions and all unmarked marginals verified.")
