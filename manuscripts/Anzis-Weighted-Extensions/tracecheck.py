"""Check the trace comparison by enumerating small affine matrix spaces."""
from fractions import Fraction as F
from itertools import product
from math import prod

def rank(rows,q):
    piv={}
    for row in rows:
        x=list(row)
        for j,z in enumerate(x):
            if not z:continue
            if j not in piv:
                piv[j]=[(v*pow(z,-1,q))%q for v in x]
                break
            x[:]=[(v-z*w)%q for v,w in zip(x,piv[j])]
    return len(piv)

for q,k in [(2,2),(2,3),(2,4),(3,2),(3,3),(5,2)]:
    c=int(k%2==0)
    eta=1 if c else q-1
    T=k*(k+1)//2
    B=prod(1-F(1,q**j) for j in range(1,k+1))
    N=q**(k*k-1)
    ns=prior=weighted=0
    for x in product(range(q),repeat=k*k-1):
        arr=x+((c-sum(x[::k+1]))%q,)
        rows=[arr[j:j+k] for j in range(0,k*k,k)]
        h=rank(rows[:-1],q)
        r=rank(rows,q)
        prior+=h==k-1
        ns+=r==k
        if h<k-1 and h==r:weighted+=q**(k-1-h)
    P=F(prior,N)
    assert P==B/(1-F(1,q))
    assert F(ns,N)==B-F(eta,q**T)
    assert F(weighted,N)==B-P+F(1,q)-F(eta,q**T)
    print('q',q,'k',k,'Q',F(ns,N),'shortfall',F(eta,q**T))

