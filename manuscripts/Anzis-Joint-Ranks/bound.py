"""Independent recursion. Keep the complete matrix class modulo scalars."""
from functools import cache
from itertools import permutations,product
def mat(x,y):return x|y<<2
def act(m,x):return (m&3 if x&1 else 0)^(m>>2 if x&2 else 0)
def mul(m,n):return mat(act(m,n&3),act(m,n>>2))
def tr(m):return (m&1)^(m>>3)
def det(m):return int(bool(m&3) and bool(m>>2) and m&3!=m>>2)
def mod(m):return min(m,m^9)
GL=[mat(x,y) for x,y in permutations(range(1,4),2)]
inv={m:next(n for n in GL if mul(m,n)==9) for m in GL}
@cache
def canon(u,v,K):
    return min((act(g,u),act(g,v),mod(mul(mul(g,K),inv[g]))) for g in GL)
@cache
def update(order,u,v,Z):
    x=(u,u%3+1,0,0)
    y=(act(Z,x[0]),act(Z,x[1]),v,v%3+1)
    piv=[]
    for i in order:
        if y[i] and (not piv or y[piv[0]]!=y[i]): piv.append(i)
        if len(piv)==2: break
    i,j=piv
    h=mul(mat(x[i],x[j]),inv[mat(y[i],y[j])])
    l,m=[i for i in order if i not in piv]
    return l,m,i,j,x[l]^act(h,y[l]),y[i],h
@cache
def steps(d):
    return tuple(sorted(range(4),key=d.__getitem__))
@cache
def degrees(d,l,m,i,j):
    return (d[l]-2,d[m]-2,d[i]+2,d[j]+2)
@cache
def transitions(order,u,v,K,c,tau):
    out=[]
    for Z in range(16):
        if tr(Z)!=c:continue
        l,m,i,j,x,y,h=update(order,u,v,Z)
        f=tr(mul(K,Z))^(tau & det(Z))
        R=K^(Z if tau else 0)
        pair=[]
        for b in (0,1):
            cp=f^b
            pair.append((*canon(x,y,R^(h if cp else 0)),cp,tr(h)))
        out.append((l,m,i,j,pair))
    return out
@cache
def F(d,u,v,K,c,tau,n):
    if min(d)<-2*n or max(d)>3+2*n:return 0
    if n==0:return 1
    counts=[0,0]
    for l,m,i,j,pair in transitions(steps(d),u,v,K,c,tau):
        e=degrees(d,l,m,i,j)
        for b,desc in enumerate(pair):
            counts[b]+=F(e,*desc,n-1)
    return min(counts)
def least(d,n):
    return min(F(d,*canon(1,y,k),c,t,n)
        for y,k,c,t in product((1,2),range(8),range(2),range(2)))
def states(D):
    for d in product(range(-D,4+D),repeat=4):
        if d[0]>=d[1] or d[2]>=d[3] or sum(d)!=6:continue
        if len(set(x%4 for x in d))==4:yield d
if __name__=="__main__":
    for h,D in [(3,1),(4,2),(5,3),(6,5),(7,7),(8,9),(9,11),(10,12)]:
        r=[(least(d,h),d) for d in states(D)]
        print(h,D,len(r),min(r),min(r)[0]/8**h,flush=True)
        if h>=7:assert min(r)[0]*64>=19*8**h
