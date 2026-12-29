"""Base-field seeds against subspaces of quadratic extensions, n <= 3.
Uses elimination on the actual sketch, including non-rational subspaces.
F_4 uses X^2+X+1; F_9 uses X^2+1. Requires standard Python 3.
"""
from itertools import product, combinations_with_replacement

def check(p):
    Q = p*p
    a = [[(i%p+j%p)%p + p*((i//p+j//p)%p) for j in range(Q)] for i in range(Q)]
    b = [[(i%p*(j%p)-i//p*(j//p))%p +
          p*((i%p*(j//p)+i//p*(j%p)-(p==2)*(i//p)*(j//p))%p)
          for j in range(Q)] for i in range(Q)]
    neg = [v.index(0) for v in a]
    assert all(1 in row for row in b[1:])

    def invertible(rows):
        rows = [row[:] for row in rows]
        for i in range(len(rows)):
            j = next((j for j in range(i,len(rows)) if rows[j][i]),None)
            if j is None:
                return False
            rows[i],rows[j] = rows[j],rows[i]
            for k in range(i+1,len(rows)):
                r,c = rows[i][i],rows[k][i]
                rows[k] = [a[b[r][v]][neg[b[c][w]]] for v,w in zip(rows[k],rows[i])]
        return True

    def dot(s,v):
        z = 0
        for x,y in zip(s,v):
            z = a[z][b[x][y]]
        return z

    n = 3
    # Hyperplanes as well as lines, including the rational subspaces.
    spaces = []
    for mask in range(1,1<<n):
        piv = [i for i in range(n) if (mask>>i)&1]
        cells = [(i,j) for i,r in enumerate(piv) for j in range(r+1,n) if j not in piv]
        for val in product(range(Q),repeat=len(cells)):
            mat = [[int(j==r) for j in range(n)] for r in piv]
            for (i,j),v in zip(cells,val):
                mat[i][j] = v
            spaces.append(mat)
    assert len(spaces)==2*(Q**2+Q+1)+1
    count = singles = missed_cyc = 0
    for poly in product(range(p),repeat=n):
        cyc = 0
        ok = [0]*len(spaces)
        for z,s in enumerate(product(range(p),repeat=n)):
            obs = [list(s)]
            for i in range(1,n):
                obs.append(obs[-1][1:]+[neg[dot(obs[-1],poly)]])
            if invertible(obs):
                cyc |= 1<<z
            for i,W in enumerate(spaces):
                if invertible([[dot(row,w) for w in W] for row in obs[:len(W)]]):
                    ok[i] |= 1<<z
        roots = sum((x**n + sum(v*x**j for j,v in enumerate(poly)))%p==0 for x in range(p))
        if p==3:
            for state,W in zip(ok,spaces):
                assert (state&cyc).bit_count() * 2**len(W) >= cyc.bit_count()
                singles+=1
        any_bad = cyclic_bad = False
        for family in combinations_with_replacement(ok,p-1):
            count+=1
            common=(1<<(p**n))-1
            for member in family:
                common &= member
            any_bad |= not common
            cyclic_bad |= not (common&cyc)
        # A cubic cannot have two distinct repeated roots.
        assert not any_bad and cyclic_bad==(roots>=2)
        missed_cyc+=cyclic_bad
    print(f"F_{p} seeds on F_{Q} subspaces, n=3, {len(spaces)} nonzero subspaces, "
          f"{count} endpoint families across {p**3} polynomials. "
          f"Polynomials with a cyclic counterexample: {missed_cyc}. "
          f"Quantitative singleton tests: {singles}. PASS")
for prime in (2,3):
    check(prime)
