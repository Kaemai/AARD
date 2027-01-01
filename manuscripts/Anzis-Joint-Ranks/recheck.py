"""Direct checks of the four joint ranks, first moments and complementary shift."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from summary import data

def rank(rows,q):
    """Ordinary row elimination, without any graph or residue normalization."""
    b = {}
    for row in rows:
        v = list(row)
        for i,x in enumerate(v):
            if x:
                if i not in b:
                    b[i] = [(a*pow(x,-1,q))%q for a in v]
                    break
                v[:] = [(a-x*y)%q for a,y in zip(v,b[i])]
    return len(b)

def direct(r,q):
    n=2*r
    joint=Counter()
    for digits in product(range(q),repeat=4*r-1):
        tape=(1,)+digits
        rows=[[tape[i-j] if j<=i else 0 for j in range(n)]
              for i in range(4*r) if i%4 in (2,3)]
        joint[rank(rows[::2],q),rank(rows[1::2],q),
              rank(rows,q),rank(rows[:-1],q)] +=1
    if q==2:
        archive=Counter({(a,b,k,h):w*2**(r-1) for s,a,b,k,h,w in data if s==r})
        assert joint==archive
    N=sum(joint.values())
    for col in [0,1]:
        assert sum(w*(q**(r-key[col])-1) for key,w in joint.items())*q**n==N*(q**r-q**(r//2))
    assert sum(w*(q**(n-k)-1) for (_,_,k,_),w in joint.items())*q**n==N*(q**n-q**(2*(r//2)))
    Q=Fraction(sum(w for (_,_,k,_),w in joint.items() if k==n),N)
    assert Q>prod(1-Fraction(1,q**h) for h in range(1,min(n,6)+1))
    print(f"q={q}, r={r}, raw tapes={N}, Q={Q}, moments verified")

def dual(r,q):
    n=2*r
    D=4*r-1
    hits=0
    for dig in product(range(q),repeat=D-1):
        t=(1,)+dig
        inv=[1]
        for i in range(1,D):
            inv.append(-sum(t[j]*inv[i-j] for j in range(1,i+1))%q)
        left=[[t[i-j] if i>=j else 0 for j in range(n)]
              for i in range(D) if i%4 in (1,2)]
        right=[[inv[i-j] if i>=j else 0 for j in range(n-1)]
               for i in range(D) if i%4 in (2,3)]
        assert n-rank(left,q)==n-1-rank(right,q)
        hits += rank(left,q)==n
    print(f"q={q}, r={r}, complementary pairs={q**(D-1)}, Q={Fraction(hits,q**(D-1))}")

if __name__=="__main__":
    for s in range(1,11):
        block=[(a,b,k,h,w) for r,a,b,k,h,w in data if r==s]
        for j in (0,1):
            assert sum(w*(2**(s-x)-1) for *key,w in block for x in [key[j]])==2**s*(2**s-2**(s//2))
        assert sum(w*(2**(2*s-k)-1) for a,b,k,h,w in block)==2**s*(2**(2*s)-2**(2*(s//2)))
    print("All ten binary joint tables verified against the three first moments.")
    for q,R in [(2,4),(3,3)]:
        for r in range(1,R+1):
            direct(r,q)
            dual(r,q)
