"""Many-variable controls. No expansion of the 2**d supports."""
from overlap import *

def wide(d,p,bad=False):
    # Horizontal index 0 is the shared variable, X_1,...,X_d are private.
    U=[];V=[];J={(0,1):1,(1,0):-1};invJ={(0,1):-1,(1,0):1}
    for i in range(1,d+1):
        K=[{} for _ in range(d+1)]
        K[0]={(i%2,1-i%2):1}
        K[i]={(0,0):i,(1,1):i}
        U.append(K)
        V.append([mul(mul(J,A,p),invJ,p) for A in K])
    if bad:V[d//2][0]={}
    ans=solve(V,U,[0]+[1]*d,2,p,cap=1)
    assert max(ans['overlap'])==0 and ans['order']==1
    assert len(ans['solutions'])==int(not bad)
    if not bad:
        v=ans['solutions'][0]
        assert set(v)=={1,2} and (v[1]+v[2])%p==0
    print("length",d,"variables",d+1,"order",ans['order'],"perturbation",bad,
          "space dimension",len(ans['solutions']),"coefficient matrices",ans['terms'])

if __name__=='__main__':
    wide(80,1009)
    wide(80,1009,True)
