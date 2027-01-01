"""Exact tests over F_2 for the short multiplier lemma and weighted extension identities."""
from fractions import Fraction as F
from itertools import combinations
from math import prod, log2, sqrt
from collections import defaultdict
from functools import cache
from endpoint import insert

@cache
def gb(d,j):
    if not 0<=j<=d:return 0
    if j==0:return 1
    return gb(d-1,j-1)+(1<<j)*gb(d-1,j)

def rank(rows):
    basis={}
    for x in rows:insert(basis,x)
    return len(basis)

def power(n):
    return F(1<<n) if n>=0 else F(1,1<<-n)

def mob(j):return (-1)**j*(1<<(j*(j-1)//2))

def spaces(S):
    # RREF starting from highest coefficient
    for j in range(len(S)+1):
        for pivots in combinations(S,j):
            choices=[(i,y) for i,p in enumerate(pivots) for y in S if y<p and y not in pivots]
            for bits in range(1<<len(choices)):
                w=[1<<p for p in pivots]
                for i,(idx,y) in enumerate(choices):
                    if bits>>i&1:w[idx]|=1<<y
                yield tuple(w)

def prob(n,S,p,W):
    base=1<<(p-1) if p else 0
    # affine row reduction, augmented RHS at bit zero
    basis={}
    for v in W:
        for j in range(n):
            y=v<<j
            insert(basis, ((y>>p)<<1)|int(bool(y&base)))
    return F(0) if 1 in basis else power(-len(basis))

def raw(n,S,p):
    P=Q=J=0
    N=1<<(n+S[-1]-p)
    for x in range(N):
        a=(x<<p)|(1<<(p-1) if p else 0)
        rows=[(a>>u)&((1<<n)-1) for u in S]
        j=rank(rows[:-1])
        ok=rank(rows)>j
        mu=len(S)-1-j
        P+=mu==0
        Q+=mu==0 and ok
        J+=(1<<mu) if mu and not ok else 0
    return tuple(F(z,N) for z in (P,Q,J))

def test(n,S,p,use_raw=True):
    h=len(S)
    g=min(y-x for x,y in zip(S,S[1:]))
    moments=[F(0)]*(h+1)
    old=[F(0)]*(h+1)
    count=[0]*(h+1)
    prices={}
    ext=defaultdict(F)
    def L(j):return 2*(n-g)*power(-g+(j*(n+g-1))//g-j)
    low=0
    for W in spaces(S):
        j=len(W)
        count[j]+=1
        cost=prob(n,S,p,W)
        moments[j]+=cost
        if not W or W[-1].bit_length()<=S[-1]:
            old[j]+=cost
        if p:continue
        prices[W]=cost
        if j<2 or g>=n:continue
        U=W[:-1]
        C=cost/prices[U]
        c=C.denominator.bit_length()-1
        ext[U]+=C-power(-n)
        if c<n:
            low+=1
            delta=W[-1].bit_length()-W[-2].bit_length()
            # Explicitly test for a relation with multiplier of degree <= c-delta.
            basis=[x<<a for x in U for a in range(n)]
            assert c>=delta
            assert rank(basis+[W[-1]<<i for i in range(c-delta+1)])<rank(basis)+c-delta+1
    assert all(count[j]==gb(h,j) for j in range(h+1))
    P=sum(mob(j)*v for j,v in enumerate(old))
    Q=sum(mob(j)*v for j,v in enumerate(moments))
    J=sum(mob(j)*(moments[j]-old[j]) for j in range(2,h+1))
    assert J==Q-P+power(h-1-n)
    assert J>=2*(moments[2]-old[2])-8*(moments[3]-old[3])
    y=S[-1]
    eligible=[i for i in S[:-1] if i>=p]
    w={}
    for i in eligible:
        delta=y-i
        T=[z for z in S if z<i and z+delta in S]
        b=sum(z>=p for z in T)
        c=eligible.index(i)
        w[i]=power(len(T)-n-min(n,delta))+(power(c)-power(b))*power(-2*n)
    assert bool(J)==bool(eligible)
    for u in eligible:assert J>=2*w[u]+sum(w[i] for i in eligible if i>u)
    if S==tuple(range(h)) and p<=h-2:assert J==power(h-n-2)
    if use_raw: assert (P,Q,J)==raw(n,S,p)
    assert Q>=prod(1-power(-i) for i in range(n-h+1,n+1))
    if p:return 0
    if g>=n:return 0
    for U,w in ext.items(): assert w<=L(len(U))
    e=[v-gb(h,j)*power(-n*j) for j,v in enumerate(moments)]
    assert all(x>=0 for x in e)
    for j in range(1,h):
        assert e[j+1]<=gb(h-j,1)*power(-n)*e[j]+L(j)*moments[j]
    R=[F(0)]+[moments[j]-old[j]-power(h-j-n)*old[j-1] for j in range(1,h+1)]
    assert all(0<=R[j+1]<=L(j)*old[j] for j in range(1,h))
    assert J-power(h-1-n)*(1-P)==sum(mob(j)*v for j,v in enumerate(R))
    if n-2*h>=sqrt(2*n)+log2(n)+6 and g>=n-2*h+3:
        assert Q-prod(1-power(-i) for i in range(n-h+1,n+1))>=e[2]/2
    return low

def replacements():
    for S,p in [((0,2,3,6,7),2),((0,2,4,5,9),4)]:
        n=len(S)
        P,Q,J=raw(n,S,p)
        others=[raw(n,S[:i]+S[i+1:],p)[1] for i in range(n)]
        assert Q==F(5,16) and all(x/2>Q for x in others)
        N=1<<(n+S[-1]-p)
        print('All adverse',S,'p',p,'tapes',N,'Q, J counts',int(Q*N),int(J*N),'deletion counts',[int(x*N) for x in others])
        if p==2:assert P==F(41,64) and J==F(11,64)

if __name__=='__main__':
    replacements()
    cases=low=0
    for n in range(3,6):
        for h in range(3,n+1):
            for s in combinations(range(1,7),h-1):
                for p in range(min(s[-1],n-1)+1):
                    low+=test(n,(0,)+s,p)
                    cases+=1
    print('Direct plus subspace cases',cases,'free low-cost extensions',low)
    for n in (40,56,72):
        for gaps in ((1,)*5,(n-5,)*5,(n-1,)*5,(n-2,n+3,n-4,n,n-5),(3,9,n,5,n+2)):
            from itertools import accumulate
            S=(0,*accumulate(gaps))
            assert n-2*len(S)>=sqrt(2*n)+log2(n)+6
            for p in (0,1,min(n-1,S[-1])):test(n,S,p,False)
    print('45 wide cases by exact subspace enumeration with h=6 and n=40,56,72')

