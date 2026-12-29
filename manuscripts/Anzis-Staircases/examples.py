"""Exact checks of the two binary examples and the conditional Hankel law.
Run with Python 3.10 or later. No external modules or input files are needed.
"""
from itertools import product
from fractions import Fraction
from math import prod

def invertible(rows,q):
    a=[list(r) for r in rows]
    for i in range(len(a)):
        hit=next((j for j in range(i,len(a)) if a[j][i]),None)
        if hit is None:
            return False
        a[i],a[hit]=a[hit],a[i]
        unit=pow(a[i][i],-1,q)
        for j in range(i+1,len(a)):
            c=a[j][i]*unit%q
            if c:
                a[j]=[(x-c*y)%q for x,y in zip(a[j],a[i])]
    return True

def B(q,b):
    return prod((1-Fraction(1,q**i) for i in range(1,b+1)),start=Fraction(1))

def check_symbols(p,h1):
    k,d=5,3
    m=p+d*(k-1)
    successes=0
    for rest in product(range(2),repeat=m-1):
        h=(1,h1)+rest
        rows=[[h[z] if (z:=p-k+1+d*i+j)>=0 else 0 for j in range(k)] for i in range(k)]
        successes+=invertible(rows,2)
    expected=B(2,d if p>=d else d-1)
    assert Fraction(successes,2**(m-1))==expected
    print(f"p={p} h1={h1} successes={successes} trials={2**(m-1)} fraction={expected}")

def conditional(q,widths):
    k,b=sum(widths),len(widths)
    total=q**(b*(k-1))
    for row in product(range(q),repeat=k):
        blocks=[]
        j=0
        for w in widths:
            blocks.append(row[j:j+w])
            j+=w
        expected=0 if not any(row) else B(q,b if any(any(x[:-1]) for x in blocks) else b-1)
        hits=0
        for tail in product(range(q),repeat=b*(k-1)):
            seq=[x+tail[i*(k-1):(i+1)*(k-1)] for i,x in enumerate(blocks)]
            hits+=invertible([[x[r+c] for x,w in zip(seq,widths) for c in range(w)]
                              for r in range(k)],q)
        assert Fraction(hits,total)==expected, (row,widths,hits,expected)
    print(f"q={q} widths={widths} rows={q**k} completions_per_row={total}")

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    for p in (4,2):
        for h1 in (0,1):
            check_symbols(p,h1)
    for q in (2,3):
        for widths in ((3,), (1,2), (2,1), (1,1,1)):
            conditional(q,widths)
    for widths in ((3,1),(2,2),(2,1,1)):
        conditional(2,widths)
    print("All comparisons passed.")
