"""Prime-field jet certificates, Python 3.10+. Uses the original formal recurrence as control."""
from itertools import combinations_with_replacement, product
from random import Random
from pathlib import Path
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from check_reduction import formal, rank

def check(test, detail):
    if not test: raise AssertionError(detail)

def add(row,j,x,p):
    v=(row.get(j,0)+x)%p
    if v: row[j]=v
    else: row.pop(j,None)

def reduce(row,piv,p):
    while row:
        i=min(row)
        if i not in piv:
            c=pow(row[i],-1,p)
            piv[i]={j:v*c%p for j,v in row.items()}
            return
        c=row[i]
        for j,v in piv[i].items(): add(row,j,-c*v,p)

def columns(C,labs,t,a,D,p):
    # Each tuple lists the indices of z in y=a+z, with multiplicity.
    # Keep a single homogeneous layer, truncated in z.
    current={}
    for j,b in enumerate(t):
        i=labs[j]
        if b:
            if a[i]: current.setdefault((),{})[j]=a[i]*b%p
            if D: current.setdefault((i,),{})[j]=b
    piv={}
    for l in range(len(t)):
        nxt={}
        for alpha,v in current.items():
            reduce(v.copy(),piv,p)
            for j,row in enumerate(C):
                u=sum(c*v.get(i,0) for i,c in row.items())%p
                if not u: continue
                i=labs[j]
                if a[i]: add(nxt.setdefault(alpha,{}),j,a[i]*u,p)
                if len(alpha)<D:
                    beta=tuple(sorted(alpha+(i,)))
                    add(nxt.setdefault(beta,{}),j,u,p)
        current={k:v for k,v in nxt.items() if v}
    return piv

def verify(C,labs,t,m,p,W,budget,export=None):
    # W is echelon, keyed by selected coordinates R.
    # Solve H U = P R U with U=[(I-YC)G,-Yt].
    # Number unknowns by coefficients of P, then H, with H(0) last.
    R=sorted(W)
    n,r=len(C),len(W)
    supp=[a for j in range(budget+1) for a in combinations_with_replacement(range(m),j)]
    U=[]
    for j,row in enumerate(C):
        fixed={l:W[i][j] for l,i in enumerate(R) if j in W[i]}
        var={l:-sum(v*W[i].get(x,0) for x,v in row.items())%p
             for l,i in enumerate(R)}
        var[r]=-t[j]%p
        U.append([((),fixed),((labs[j],),{l:x for l,x in var.items() if x})])
    residual=sorted(set(range(n))-set(R))
    count=len(residual)*r*len(supp)
    last=count+len(supp)-1
    piv={}
    equations=[]
    for u,j in enumerate(residual):
        block={}
        for b,beta in enumerate(supp):
            for i,row in enumerate(R+[j]):
                v=(u*r+i)*len(supp)+b if i<r else (count+b-1 if b else last)
                for alpha,entries in U[row]:
                    gamma=tuple(sorted(alpha+beta))
                    for l,c in entries.items():
                        add(block.setdefault((gamma,l),{}),v,c if i<r else -c,p)
        for eq in block.values():
            equations.append(eq)
            reduce(eq.copy(),piv,p)
            if last in piv: return False
    # Solve and recheck ALL coefficient equations, not just independent ones.
    sol={last:1}
    for i in sorted(piv,reverse=True):
        sol[i]=-sum(c*sol.get(j,0) for j,c in piv[i].items() if j!=i)%p
    check(all(sum(c*sol.get(j,0) for j,c in eq.items())%p==0 for eq in equations),'product')
    if export is not None:
        # For the paper example, export constant and m linear components
        # using triples (row, column, coefficient), indexed from zero.
        check(budget==1,'sample requires degree one')
        H=[1]+[sol.get(count+i,0) for i in range(m)]
        J=[[[j,i,1] for i,j in enumerate(R)]]+[[] for _ in range(m)]
        for u,j in enumerate(residual):
            for i in range(r):
                for b in range(m+1):
                    val=sol.get((u*r+i)*(m+1)+b,0)
                    if val: J[b].append([j,i,val])
        export.update(H=H,J=J,R=R,prime=p,labels=labs,t=t,
                      C=[[i,j,x] for i,row in enumerate(C) for j,x in row.items()],
                      G=[[i,j,x] for j,c in enumerate(R) for i,x in W[c].items()])
    return True

def run(C,labs,t,a,p,s):
    k=len(columns(C,labs,t,a,0,p))
    W=columns(C,labs,t,a,min(s*(s+1)//2,len(t)),p)
    gap=len(W)-k
    return k,W,gap<=s and verify(C,labs,t,len(a),p,W,gap)

def family(m,b,c,p):
    A=list(range(2,m))+list(range(m))*(b-1)
    H=[j for j in range(m) for _ in range(c-(j<2))]
    labs=[0,0,1,1]+A+H
    n=m*(b+c)
    end=len(A)+3
    C=[{end:1,n-1:1},{2:1},{end:1},{0:1}]
    C+=[{j-1:1} for j in range(4,end+1)]
    C+=[{1:1,3:p-1}]+[{j-1:1} for j in range(end+2,n)]
    return C,labs,[1,0,1,0]+[0]*(n-4)

def main():
    rng=Random(147281)
    results,gaps=Counter(),Counter()
    for p in (2,3,5,7):
        for j in range(125):
            n=rng.randrange(2,8)
            m=rng.randrange(2,min(n,4)+1)
            labs=list(range(m))+[rng.randrange(m) for _ in range(n-m)]
            rng.shuffle(labs)
            t=[rng.randrange(p) for _ in range(n)]
            a=[rng.randrange(p) for _ in range(m)] if j%4 else [0]*m
            dense=[[rng.randrange(p) if rng.randrange(3) else 0 for _ in t] for _ in t]
            C=[{i:v for i,v in enumerate(row) if v} for row in dense]
            truth=formal(dense,labs,p,t)
            for s in range(3):
                k,W,ok=run(C,labs,t,a,p,s)
                if not s: gaps[len(truth)-k]+=1
                check(ok==(len(truth)<=k+s),('budget',p,j,s))
                test=[[v.get(i,0) for i in range(n)] for v in W.values()]
                check(rank(test+truth,p)==len(truth) and (not ok or len(W)==len(truth)), 'span')
                reason='certified' if ok else ('dimension' if len(W)>k+s else 'failed system')
                results[s,reason]+=1
    print('Seed 147281. 500 systems over F2,F3,F5,F7. Independent homogeneous expansion.')
    print('true gaps',sorted(gaps.items()))
    print('s, certified, dimension rejection, inconsistent certificate')
    for s in range(3):
        print(s,*(results[s,key] for key in ('certified','dimension','failed system')))
    counts=[0,0]
    for data in product((0,1),repeat=12):
        dense=[list(data[3*i:3*i+3]) for i in range(3)]
        t=data[9:]
        C=[{j:v for j,v in enumerate(row) if v} for row in dense]
        labs=[0,0,1]
        r=len(formal(dense,labs,2,t))
        for a in ((1,1),(1,0)):
            k,W,ok=run(C,labs,t,a,2,1)
            check(ok==(r<=k+1) and (not ok or len(W)==r),'exhaustive')
            counts[int(ok)]+=1
    print('All 4096 F2 systems, labels (1,1,2), two seeds, s=1. Rejected, accepted:',counts)
    for m,b,c in [(3,1,2),(4,3,3),(8,4,4),(8,7,3),(12,8,4)]:
        for p in (2,3,5):
            C,labs,t=family(m,b,c,p)
            for s in (0,1):
                k,W,ok=run(C,labs,t,[1]*m,p,s)
                check(k==m*b and len(W)==m*b+s and ok==bool(s),(m,b,c,p,s))
        print('m,b,c=%s n=%d k=%d r=%d checked over F2,F3,F5'%((m,b,c),len(t),k,len(W)))
    C,labs,t=family(8,4,4,5)
    W=columns(C,labs,t,[1]*8,1,5)
    check(not verify(C,labs,t,8,5,W,0),'constant multiplier')
    check(verify(C,labs,t,8,5,W,1),'affine multiplier')
    print('64 states over F5. Constant multiplier rejected, affine multiplier verified.')
    print('PASS')

if __name__=='__main__': main()
