"""Direct checks over prime fields. Standard library only. Python 3.10+."""
from itertools import combinations, product
from collections import Counter
from functools import lru_cache

@lru_cache(None)
def parts(n,cap):
    if not n:
        return ((),)
    return tuple((a,)+s for a in range(1,min(cap,n)+1) for s in parts(n-a,a))

@lru_cache(None)
def types(n,mixed):
    return tuple((s,p,r) for i in range(n+1) for j in range(n-i+1)
                 if mixed or i+j==0 for s in parts(n-i-j,n)
                 for p in parts(i,i) for r in parts(j,j))

def rank(X):
    return sum(map(sum,X))-len(X[0])

def spaces(domain,n,q):
    """One reduced row echelon basis per domain subspace."""
    for k in range(len(domain)+1):
        for piv in combinations(domain,k):
            free = [(i,j) for i,p in enumerate(piv) for j in domain if j>p and j not in piv]
            for entries in product(range(q),repeat=len(free)):
                U=set()
                for c in product(range(q),repeat=k):
                    x=[0]*n
                    for i,p in enumerate(piv):
                        x[p]=c[i]
                    for (i,j),v in zip(free,entries):
                        x[j]=(x[j]+c[i]*v)%q
                    U.add(tuple(x))
                yield U

def direct(B,n,q):
    domain,ends,diagonal,j=[],set(),[],0
    for kind,blocks in enumerate(B):
        for size in blocks:
            domain.extend(range(j,j+size-(kind==0)))
            j+=size
            ends.add(j-1)
            diagonal.extend([int(kind==2)]*size)
    def T(x):
        return tuple(((x[i-1] if i and i-1 not in ends else 0)+diagonal[i]*x[i])%q
                     for i in range(n))
    dims={q**i:i for i in range(n+1)}
    def conjugate(h):
        return tuple(sum(v>=j for v in h) for j in range(1,max(h,default=0)+1))
    def classify(U):
        d=[n]
        while True:
            d.append(dims[len(U)])
            smaller={x for x in U if T(x) in U}
            if smaller==U:
                break
            U=smaller
        def primary(a):
            y=list(U)
            prev,h=0,[]
            for _ in range(n):
                y=[tuple((b-a*c)%q for b,c in zip(T(x),x)) for x in y]
                z=dims[sum(not any(x) for x in y)]
                h.append(z-prev)
                if prev==z:
                    break
                prev=z
            return conjugate(h)
        return (conjugate([a-b for a,b in zip(d,d[1:])]),primary(0),primary(1))
    return Counter(classify(U) for U in spaces(domain,n,q))

def contained(X,Y):
    return all(len(a)<=len(b) and all(i<=j for i,j in zip(a,b)) for a,b in zip(X[1:],Y[1:]))

@lru_cache(None)
def hom(X,Y):
    return (sum(max(b-a+1,0) for a in X[0] for b in Y[0]) +
            len(X[0])*sum(map(sum,Y[1:])) +
            sum(min(i,j) for a,b in zip(X[1:],Y[1:]) for i in a for j in b))

def det(M):
    # All proper leading minors in these applications are positive.
    prev=1
    for i in range(len(M)-1):
        p=M[i][i]
        assert p>0
        for r in range(i+1,len(M)):
            for c in range(i+1,len(M)):
                z=p*M[r][c]-M[r][i]*M[i][c]
                assert z%prev==0
                M[r][c]=z//prev
        prev=p
    return M[-1][-1]

def formula(A,B,n,q):
    if rank(A)>rank(B) or not contained(A,B):
        return 0
    P=[X for m in range(n) for X in sorted(types(m,True),key=rank)
       if len(X[0])<=len(A[0]) and contained(X,B)]
    def minor(Z):
        return det([[q**hom(X,Y) for Y in P+[Z]] for X in P+[A]])
    num,den=minor(B),minor(A)
    assert den>0 and num%den==0
    return num//den

def coordinates(X,n):
    H=tuple(sum(x>=t for x in p) for p in X[1:] for t in range(1,n+1))
    D=tuple(sum(H)+sum(max(a-t,0) for a in X[0]) for t in range(n+1))
    return H,D

def cover(ca,cb):
    H,D=ca
    J,E=cb
    if any(b-a not in (0,1) for a,b in zip(H,J)):
        return False
    r=[b-a for a,b in zip(D,E)]
    return r[1]==1 and all(y<=x or (x==t and y==t+1) for t,(x,y) in enumerate(zip(r,r[1:])))

def test_order(T,counts,n):
    coords={A:coordinates(A,n) for A in T}
    assert len(set(coords.values()))==len(T)
    index={v:A for A,v in coords.items()}
    for A in T:
        for B in T:
            if rank(B)==rank(A)+1:
                assert cover(coords[A],coords[B])==(counts[B][A]>0)
    intervals=0
    for B in T:
        for A in counts[B]:
            if A==B:
                continue
            intervals+=1
            H,D=coords[A]
            J,E=coords[B]
            d=rank(B)-rank(A)
            weights=[sum(b-a>=d-i+1 for a,b in zip(H,J)) for i in range(1,d+1)]
            last=A
            for j in range(1,d+1):
                h=tuple(max(a,b-(d-j)) for a,b in zip(H,J))
                e=tuple(max(a+sum(min(m,t) for m in weights[:j]),b-(d-j)*t)
                        for t,(a,b) in enumerate(zip(D,E)))
                C=index[h,e]
                assert counts[C][last] and rank(C)==rank(last)+1
                for X in counts[B]:
                    if rank(X)==rank(C) and counts[X][A]:
                        assert all(x<=y for u,v in zip((h,e),coords[X]) for x,y in zip(u,v))
                last=C
            assert last==B
    return intervals

def run():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    for q,limit in [(2,6),(3,5)]:
        for n in range(1,limit+1):
            T=types(n,n<=4)
            counts={B:direct(B,n,q) for B in T}
            for B in T:
                assert set(counts[B])<=set(T)
                for A in T:
                    assert formula(A,B,n,q)==counts[B][A],(q,n,A,B)
            intervals=test_order(T,counts,n)
            print(f"q={q} n={n} pairs={len(T)**2} subspaces={sum(sum(c.values()) for c in counts.values())} strict_intervals={intervals}")
    print("All comparisons passed.")

if __name__=="__main__":
    run()
