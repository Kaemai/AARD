"""Compare all intertwiner spaces against an independent word expansion."""
from overlap import *
from itertools import permutations
from random import Random

def brute(F,w,p):
    P={():eye(w)}
    for W in F:
        T=defaultdict(dict)
        # dehomogenize z=1. The omitted exponent is uniquely determined.
        for m,A in P.items():
            ax(T[m],1,A,p)
            for i,B in enumerate(W):
                for (x,y),b in B.items():
                    for j in range(w):
                        add(T[tuple(sorted(m+(i,)))],(j,y),A.get((j,x),0)*b,p)
        P={k:v for k,v in T.items() if v}
    return P

def check(V,U,a,w,p):
    z=solve(V,U,a,w,p)
    M=brute(V,w,p);N=brute(U,w,p)
    assert len(z['solutions'])==w*w-len(basis(equations(M,N,w,p),p))
    for v in z['solutions']:
        J={divmod(t,w):x for t,x in v.items()}
        for i in set(M)|set(N):assert mul(M.get(i,{}),J,p)==mul(J,N.get(i,{}),p)
    return z

def det_check(R,w,p):
    A={(i,j):R.randrange(-3,4) for i in range(w) for j in range(w)}
    coeff=[0]*(w+1)
    for s in permutations(range(w)):
        sign=(-1)**sum(i>j for k,i in enumerate(s) for j in s[k+1:])
        g=[sign]
        for i,j in enumerate(s):g=prod(g,[A[i,j],int(i==j)],p)
        for i,c in enumerate(g):coeff[i]=red(coeff[i]+c,p)
    assert coeff==charpoly(A,w,p)

def special(d,p,swaps,perturb=False):
    # Factor changes with no adjacent commutation at the swap.
    W=[[{(0,0):2*i+1,(1,1):2*i+2},{(0,1):1},{(1,0):1}] for i in range(d)]
    V=[[A.copy() for A in layer] for layer in W]
    for i in swaps:
        a,b,c,e=range(2*i+1,2*i+5)
        W[i][2]={};W[i+1][2]={}
        W[i+1][1]={(0,1):2}
        V[i]=[{(0,0):c,(1,1):b},{(0,1):-3},{}]
        V[i+1]=[{(0,0):a,(1,1):e},{(0,1):6},{}]
        # 1+2=(-3)+6, 2a+e=6c-3e
    if perturb:V[0][1][0,0]=1
    return V,W

def run():
    for p in [0,2,3,5,101]:
        R=Random(991);short=0
        for i in range(60):
            w=2+i%2;n=2+i%2;d=5+i%4
            def layer():return [{(a,b):R.randrange(-2,3) for a in range(w) for b in range(w)} for _ in range(n)]
            V=[layer() for _ in range(d)]
            U=V if i%3==0 else ([layer() for _ in V] if i%3==1 else V[::-1])
            z=check(V,U,[R.randrange(1,9) for _ in range(n)],w,p)
            short+=z['order']<d
            det_check(R,1+i%5,p)
        print('field',p,'60 full-kernel comparisons passed, strictly lower order',short)
    for p in (0,101):
        for perturb in (False,True):
            V,U=special(12,p,[1,5,9],perturb)
            z=check(V,U,[1,0,0],2,p)
            assert max(z['overlap'])==1 and z['order']==4
            assert len(z['solutions'])==int(not perturb)
            print('field',p,'three swaps d=12, perturbation',perturb,'solution dimension',len(z['solutions']))
    for p in (3,7,13,19,31):
        omega=1 if p==3 else next(i for i in range(2,p) if pow(i,3,p)==1)
        V=[[{(0,0):1},{(0,0):pow(omega,i,p)}] for i in range(3)]
        U=[[{(0,0):1},{}] for i in range(3)]
        assert jets(V,[1,0],1,p,2)==jets(U,[1,0],1,p,2)
        z=check(V,U,[1,0],1,p)
        assert max(z['overlap'])==1 and not z['solutions']
    print('five order-three obstructions at overlap one passed')
    p=1009;d=80;V,U=special(d,p,list(range(1,d-1,3)))
    z=solve(V,U,[1,0,0],2,p,cap=4)
    assert len(z['solutions'])==1 and max(z['overlap'])==1
    print('d=80 with 26 noncommuting swaps, order',z['order'],'terms',z['terms'],'dimension 1')
    # An all-unipotent chain has one repeated root on every line.
    w=2;d=20
    V=[[{(i%2,1-i%2):1}] for i in range(d)]
    z=solve(V,V,[1],w,101,cap=4)
    assert z['solutions'] is None and max(z['overlap'])==20
    print('high overlap declined as expected')

if __name__=='__main__':run()
