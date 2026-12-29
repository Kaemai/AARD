#!/usr/bin/env python3
"""Deterministic small-instance checks over prime fields, standard Python 3.10+.
The d=1 determinant subroutine uses a shortest path. At d=2 a tiny
interpolation test substitutes for an external rank-two algorithm.
All formal reference spaces use homogeneous coefficient recursion.
"""
from itertools import product, combinations
from math import prod
from collections import Counter, deque
from random import Random
from check_family import eliminate, require

def dot(a,b,p):
    return sum(u*v for u,v in zip(a,b)) % p

def mv(A,b,p):
    return [dot(a,b,p) for a in A]

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def tr(A):
    return [list(x) for x in zip(*A)]

def mm(A,B,p):
    return tr([mv(A,b,p) for b in tr(B)])

def rank(A,p):
    return eliminate(A,p)[0] if A and A[0] else 0

def det(A,p):
    return eliminate(A,p)[1]

def sub(A,B,p):
    return [[(a-b)%p for a,b in zip(x,y)] for x,y in zip(A,B)]

def reduce_matrix(A,p):
    """Compute L,R with L A R = diag(I,0), and the pivot count."""
    n=len(A)
    U,V=eye(n),eye(n)
    B=[list(row) for row in A]
    for k in range(n):
        ij=next(((i,j) for i in range(k,n) for j in range(k,n) if B[i][j]%p),None)
        if ij is None:
            return U,V,k
        i,j=ij
        for mat in [B,U]:
            mat[k],mat[i]=mat[i],mat[k]
        for mat in [B,V]:
            for row in mat:
                row[k],row[j]=row[j],row[k]
        s=pow(B[k][k],-1,p)
        for mat in [B,U]:
            mat[k]=[s*z%p for z in mat[k]]
        for i in range(n):
            if i==k: continue
            s=B[i][k]
            for mat in [B,U]:
                mat[i]=[(z-s*w)%p for z,w in zip(mat[i],mat[k])]
        for j in range(n):
            if j==k: continue
            s=B[k][j]
            for mat in [B,V]:
                for row in mat:
                    row[j]=(row[j]-s*row[k])%p
    return U,V,n

def inverse(A,p):
    U,V,k=reduce_matrix(A,p)
    require(k==len(A),'singular inverse')
    return mm(V,U,p)

def one(A,updates,p,stats):
    """Test determinant of A+sum_i x_i u_i v_i^T."""
    old=-1
    while True:
        L,R,k=reduce_matrix(A,p)
        require(k>old,'no increase')
        if k==len(A): return True
        old=k
        B=[(mv(L,u,p),mv(tr(R),v,p)) for u,v in updates]
        paths={i:[i] for i,(u,v) in enumerate(B) if any(v[k:])}
        queue=deque(paths)
        while queue:
            i=queue.popleft()
            if any(B[i][0][k:]): break
            for j,(u,v) in enumerate(B):
                if j not in paths and dot(v[:k],B[i][0][:k],p):
                    paths[j]=paths[i]+[j]
                    queue.append(j)
        else:
            return False
        stats['path increases']+=1
        stats['longest path']=max(stats['longest path'],len(paths[i]))
        for j in paths[i]:
            u,v=updates[j]
            A=[[(a+x*y)%p for a,y in zip(row,v)] for row,x in zip(A,u)]

def formal(C,blocks,p,t=None):
    """Numerator degree is at most n, so the first n homogeneous layers suffice."""
    n,m=len(C),max(blocks)+1
    width=n if t is None else 1
    cur={(0,)*m:eye(n) if t is None else [[x] for x in t]}
    basis=[]
    for l in range(1,n+1):
        layer={}
        for alpha,Q in cur.items():
            for i,label in enumerate(blocks):
                beta=alpha[:label]+(alpha[label]+1,)+alpha[label+1:]
                layer.setdefault(beta,[[0]*width for _ in range(n)])[i]=Q[i]
        for B in layer.values():
            v=sum(B,[])
            if rank(basis+[v],p)>len(basis): basis.append(v)
        cur={b:mm(C,B,p) for b,B in layer.items() if any(sum(B,[]))}
    return basis

def balanced(G,blocks,p):
    l=len(G)
    choices=[]
    for P in combinations(range(len(blocks)),l):
        W=[[v[j] for j in P] for v in G]
        if rank(W,p)!=l: continue
        counts=[sum(blocks[j]==a for j in P) for a in range(max(blocks)+1)]
        choices.append((sum(x*x for x in counts),P,counts))
    _,P,c=min(choices)
    L=mm(tr(G),inverse(tr([[v[j] for j in P] for v in G]),p),p) if l else [[] for _ in blocks]
    return list(P),c,L

def trial(C,blocks,t,p,d,stats):
    n,m=len(C),max(blocks)+1
    G=[]
    calls=0
    while True:
        P,c,L=balanced(G,blocks,p)
        factor=prod(x+1 for x in c if x>d)
        CL=mm(C,L,p) if G else [[] for _ in blocks]
        for j in range(n):
            if j in P: continue
            rows=P+[j]
            labels=[blocks[i] for i in rows]
            a=[labels.count(k) for k in range(m)]
            heavy=[i for i,x in enumerate(a) if x>d]
            light=[i for i,x in enumerate(a) if x<=d and x>0]
            require(prod(a[k]+1 for k in heavy)<=(d+2)*factor,'budget')
            const=[L[i]+[0] for i in rows]
            slope=[CL[i]+[t[i]] for i in rows]
            def border(y):
                return [[(u-y[h]*v)%p for u,v in zip(A,B)]
                        for A,B,h in zip(const,slope,labels)]
            def oracle(y,free):
                nonlocal calls
                calls+=1
                if not free: return bool(det(border(y),p))
                if d==1:
                    updates=[(eye(len(rows))[labels.index(k)],
                              [(-x)%p for x in slope[labels.index(k)]]) for k in free]
                    return one(border(y),updates,p,stats)
                for vals in product(*(range(a[k]+1) for k in free)):
                    z=y[:]
                    for k,v in zip(free,vals): z[k]=v
                    if det(border(z),p): return True
                return False
            for vals in product(*(range(a[k]+1) for k in heavy)):
                y=[0]*m
                for k,x in zip(heavy,vals): y[k]=x
                if not oracle(y,light): continue
                for i,k in enumerate(light):
                    for x in range(d+1):
                        y[k]=x
                        if oracle(y,light[i+1:]): break
                    else: raise AssertionError('specialization failed')
                require(det(border(y),p)!=0,'zero border')
                D=sub(eye(n),[[y[b]*v for v in row] for b,row in zip(blocks,C)],p)
                stats['pole escapes']+=int(det(D,p)==0)
                v=[y[b]*x%p for x,b in zip(t,blocks)]
                for _ in range(n):
                    if rank(G+[v],p)>len(G):
                        G.append(v)
                        break
                    v=[y[b]*x%p for x,b in zip(mv(C,v,p),blocks)]
                else: raise AssertionError('no escape')
                break
            else: continue
            break
        else:
            require(calls<=(d+2)*n*(n+1)//2*factor+len(G)*m*(d+1),'query bound')
            stats['total queries']+=calls
            stats['instances']+=1
            stats['accepted columns']+=len(G)
            return G

def matrix_tests(C,labels,K,p,counter):
    n,m=len(C),max(labels)+1
    W=[]
    for y in product(range(p),repeat=m):
        Y=[[int(i==j)*y[labels[i]] for j in range(n)] for i in range(n)]
        D=sub(eye(n),mm(Y,C,p),p)
        if not det(D,p): continue
        R=mm(inverse(D,p),Y,p)
        if rank(W+[sum(R,[])],p)>len(W): W.append(sum(R,[]))
        for i in range(m):
            Z=[row if h!=i else [0]*n for row,h in zip(Y,labels)]
            E=sub(eye(n),mm(C,Z,p),p)
            if not det(E,p): continue
            R0=mm(Z,inverse(E,p),p)
            val=dot(sum(K,[]),sum(sub(R,R0,p),[]),p)
            idx=[j for j,z in enumerate(labels) if z==i]
            b=2*n*len(idx)
            A=[[0]*(b+1) for _ in range(b+1)]
            for a,j in enumerate(idx):
                r=2*n*a
                for k in range(n):
                    A[r+k][r:r+n]=D[k]
                    A[r+k+n][r:r+n]=[(-v)%p for v in tr(K)[k]]
                    A[r+k+n][r+n:r+2*n]=E[k]
                A[r+j][b]=1
                A[b][r+j+n]=p-1
            RHS=(y[i]*det(A,p))%p
            LHS=(val*pow(det(D,p)*det(E,p),len(idx),p))%p
            require(LHS==RHS,'wrong bordered trace formula')
            counter['trace tests']+=1
    # Here p=7 and n<=3, so the regular grid spans by degree at most 2n.
    V=formal(C,labels,p)
    require(rank(W+V,p)==len(W)==len(V),'matrix span disagreement')
    counter['full spans']+=1

def main():
    rng=Random(381751)
    stats={1:Counter(),2:Counter()}
    matrix=Counter()
    for labels,p,trials in [([0,0,1,2],5,160),([0,0,0,1,1],7,160),([0,0,1],7,40)]:
        n=len(labels)
        for test in range(trials):
            def entry():
                return rng.randrange(p) if rng.random() < (0.4 if test%2 else 1) else 0
            C=[[entry() for j in range(n)] for i in range(n)]
            t=[entry() for i in range(n)]
            V=formal(C,labels,p,t)
            for d in [1,2]:
                G=trial(C,labels,t,p,d,stats[d])
                require(len(V)==len(G)==rank(V+G,p),(p,test,d,'response span'))
            if n==3:
                K=[[entry() for j in range(n)] for i in range(n)]
                matrix_tests(C,labels,K,p,matrix)
    for d in [1,2]:
        print('Threshold',d,dict(stats[d]))
    print('Matrix response',dict(matrix))
    print('PASS')
if __name__=='__main__':
    main()
