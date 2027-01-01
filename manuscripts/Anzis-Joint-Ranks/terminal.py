"""Binary terminal singleton proof. Place next to simple.py, run python3 terminal.py."""
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from collections import Counter
import simple as S

# Store a direction for the kernel of the first output coordinate.
# Terminal payoffs use denominator 2. Every preceding step costs a factor 8.

def step(flags,P,M):
    fixed=iter(P)
    fresh=iter(((2,M>>2),(1,M&3)))
    cols=[next(fresh) if a else (0,next(fixed)) for a in flags]
    piv=[]
    for j,(v,u) in enumerate(cols):
        if u and (not piv or u!=cols[piv[0]][1]):
            piv.append(j)
            if len(piv)==2:break
    i,j=piv
    h=S.mul(4*cols[i][0]+cols[j][0],S.inverse(4*cols[i][1]+cols[j][1]))
    k=next(k for k in range(4) if k not in piv)
    x=cols[k][0]^S.act(h,cols[k][1])
    y=cols[i][1]
    assert x and y
    return tuple(piv),x,y,h

flags3=sorted(set((a==b,a==m,b==m) for a,b,m in product((1,2,3),repeat=3)))
@cache
def laws(flags,eq,lo,hi):
    rules=set()
    for P in permutations((1,2,3),2):
        if (P[0]==2)!=eq:continue
        for marker in (1,2,3):
            if (marker==2)!=lo or (marker==P[0])!=hi:continue
            for c in (0,1):
                law=Counter()
                for M in range(16):
                    if S.trace(M)!=c:continue
                    piv,x,y,D=step(flags,P,M)
                    law[piv,x==y,x==marker,y==marker]+=1
                rules.add(tuple(sorted(law.items())))
    return tuple(sorted(rules))
@cache
def lower(s,eq,lo,hi,h):
    if s[0][0]<-3-2*h or s[-1][0]>4+2*h:return 0
    if h==0:
        if s[0][0]>0 or s[1][0]<1:return 0
        return 1 if s[0][1] else 2*int(not hi)
    flags=tuple(a for d,a in s)
    return min(sum(count*lower(S.update(s,piv),*bits,h-1)
            for (piv,*bits),count in law)
        for law in laws(flags,eq,lo,hi))
def check(b,h):
    states=list(S.states(b))
    worst=min(lower(s,*f,h) for s in states for f in flags3)
    bound=Fraction(worst,2*8**h)
    assert bound == Fraction(39,128)
    unconditional=bound if b==2 else (1-Fraction(2,2**b))*bound
    assert unconditional > S.B(5)
    if h>=4: assert bound >= Fraction(77,256)>S.B(5)
    print(f'b={b}, h={h}, states={len(states)*len(flags3)}, conditional={bound}, Q>={unconditional}')

def direct(u):
    n=2*u+1
    rows=[4*i+j for i in range(u) for j in (2,3)]+[4*u+2]
    hits=0
    # Full original binary tape, X_0=1, without any normalization.
    for bits in range(1<<(4*u+2)):
        X=(bits<<1)+1
        pivots={}
        for k in rows:
            row=sum((((X >> (k-j))&1) << j) for j in range(min(k+1,n)))
            while row and row.bit_length() in pivots:
                row^=pivots[row.bit_length()]
            if not row:
                break
            pivots[row.bit_length()]=row
        else:
            hits+=1
    Q=Fraction(hits,1<<(4*u+2))
    assert Q > S.B(min(5,n))
    print(f'u={u}, Q={Q} > B_{min(5,n)}')

if __name__=='__main__':
    for u in range(1,5):
        direct(u)
    for h in range(3,8):
        # At s=1 all centered degrees already lie in [-2,5].
        b=2
        vals=[lower(s,*f,h) for s in S.states(b) for f in flags3]
        bound=Fraction(min(vals),2*8**h)
        assert bound>=Fraction(19,64) and bound>S.B(2*h+3)
        if h>=4: assert bound >= Fraction(77,256)>S.B(5)
        print(f'b={b}, h={h}, states={len(vals)}, Q>={bound}')
    check(7,7)
