"""Exact binary checks of the endpoint bounds and virtual sampling law."""
from fractions import Fraction as F
from itertools import combinations
from math import prod


def insert(basis, vector):
    while vector:
        key = vector.bit_length()
        if key not in basis:
            basis[key] = vector
            return True
        vector ^= basis[key]
    return False


def check(k, S, y, p):
    m = len(S)
    e = k - m
    delta = y - max(S)
    mask = (1 << k) - 1
    n = 1 << (y + k - p)
    base = 1 << (p - 1) if p else 0

    def cols(x):
        for j in range(k):
            yield sum(((x >> (z + j)) & 1) << i for i, z in enumerate(S))

    def misses(col):
        pivots = {}
        first = None
        for j, c in enumerate(col):
            if not insert(pivots, c):
                if first is None:
                    first = j
                if j + 1 - len(pivots) > e:
                    return True, j - first < delta
        return False, False

    full = plus = weighted = early = a_ok = 0
    for z in range(n):
        x = (z << p) | base
        pivots = {}
        for u in S:
            insert(pivots, (x >> u) & mask)
        mu = m - len(pivots)
        dep = not insert(pivots, x >> y)
        full += mu == 0
        plus += mu == 0 and not dep
        if mu:
            weighted += (1 << mu) * dep
            early += misses(cols(x))[1]
        if delta > e and p < m:
            pivots.clear()
            a_ok += all(insert(pivots, (x >> u) & ((1 << (m-1))-1))
                        for u in S[:-1])

    bad_star = early_star = 0
    for z in range(1 << (y - p)):
        for alpha in range(1 << m):
            x = (z << p) | base
            hist = []
            for j in range(k):
                c = sum(((x >> (u + j)) & 1) << i for i,u in enumerate(S))
                hist.append(c)
                x |= ((alpha & c).bit_count() & 1) << (y+j)
            bad, close = misses(hist)
            bad_star += bad
            early_star += close
    assert weighted == bad_star and early == (early_star << e)
    assert (weighted << e) >= early
    assert (weighted << (2*e+1)) >= a_ok
    t = F(1, 2)
    de = ((1-t**e)*full-plus)/n
    assert de == (t**e*(n-full)-weighted)/n
    assert de <= t**(min(k-p, delta)+1)
    powers = []
    for h in range(k-delta):
        a = p - 1 - h
        if a not in S:
            powers.append(k-h-sum(i<a for i in S))
    assert len(powers) == len(set(powers))
    assert de <= sum(t**(1+power) for power in powers)
    if all(i in S for i in range(p)):
        assert (de == 0 if delta >= k-p else de <= t**(1+delta))
    return n


def tail_bounds():
    t = F(1,2)
    def B(r):
        return prod(1-t**i for i in range(1,r+1))

    for v in range(1, 10):
        for R in range(1,v+2):
            d = 1 + (R == v+1)
            r = v+R
            L = (v-1).bit_length()
            G = sum(t**(a+b-3) for a,b in combinations(range(1,R+1),2))
            U = B(v)*t**(v-R+2)*G
            W = t**d*sum(B(j) for j in range(v))/v
            assert U < (B(r)-B(r+d))/t**(r+1)
            assert U+W < (B(r)-B(r+d+L+1))/t**(r+1)
    print("Checked shorter-distance constants through v=9.")


if __name__ == '__main__':
    total = cases = 0
    for k in range(2,6):
        for y in range(1,8):
            for m in range(1,min(k-1,y)+1):
                for s in combinations(range(1,y),m-1):
                    for p in range(min(y,k-1)+1):
                        total += check(k,(0,)+s,y,p)
                        cases += 1
    print("Checked", cases, "binary endpoint configurations and", total, "ordinary tapes.")
    tail_bounds()
