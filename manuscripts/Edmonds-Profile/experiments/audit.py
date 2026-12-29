"""Independent sample checker. No solver import and no symbolic algebra package.
Zero-based sparse triples in the sample. Only verifies this stated input.
"""
import json
from pathlib import Path
from copy import deepcopy

def require(b,msg):
    if not b: raise ValueError(msg)

def dense(triples,n,r):
    M=[[0]*r for i in range(n)]
    for i,j,a in triples:
        require(0<=i<n and 0<=j<r and 0<a<5 and not M[i][j], 'invalid entry')
        M[i][j]=a
    return M

def rank(rows):
    M=[list(r) for r in rows]
    k=0
    for j in range(len(M[0])):
        u=next((i for i in range(k,len(M)) if M[i][j]%5),None)
        if u is None: continue
        M[u],M[k]=M[k],M[u]
        for i in range(k+1,len(M)):
            if M[i][j]%5:
                M[i]=[(x*M[k][j]-M[i][j]*y)%5 for x,y in zip(M[i],M[k])]
        k+=1
    return k

def audit(S):
    n,r,m=64,33,8
    require(S['prime']==5 and S['seed']==[1]*m,'field or direction')
    C=dense(S['C'],n,n)
    lab,t=S['labels'],S['t']
    expected=[0,0,1,1]+list(range(2,8))+list(range(8))*3
    expected+=[0]*3+[1]*3+[i for i in range(2,8) for _ in range(4)]
    require(lab==expected and t==[int(i in (0,2)) for i in range(n)],'gain or input')
    def apply(x):
        return [(x[33]+x[63])%5,x[2],x[33],x[0]]+x[3:33]+[(x[1]-x[3])%5]+x[34:63]
    for j in range(n):
        require([row[j] for row in C]==apply([int(i==j) for i in range(n)]),'wiring')
    G=dense(S['G'],n,r)
    R=S['R']
    require(len(R)==r and all(0<=i<n for i in R) and rank([G[i] for i in R])==r,'projection')
    # Compute value and first derivatives using the wiring, without the solver.
    val=t
    deriv=[[x if lab[i]==j else 0 for i,x in enumerate(t)] for j in range(m)]
    seeds,jet=[],[]
    for step in range(n):
        seeds.append(val)
        jet.extend([val]+deriv)
        val=apply(val)
        deriv=[[(x+(val[i] if lab[i]==j else 0))%5 for i,x in enumerate(apply(row))]
               for j,row in enumerate(deriv)]
    require(rank(seeds)==32 and rank(jet)==r and rank(jet+list(zip(*G)))==r,'jet span')
    # Form all components of U. A coefficient is indexed by 0 or by label+1.
    U=[[row+[0] for row in G]]
    CG=list(zip(*(apply(list(col)) for col in zip(*G))))
    for l in range(m):
        U.append([[(-v)%5 for v in list(CG[i])+[t[i]]] if lab[i]==l else [0]*(r+1)
                  for i in range(n)])
    H,J=S['H'],S['J']
    require(len(J)==len(H)==m+1 and H[0]==1 and all(0<=a<5 for a in H),'multiplier')
    for block in J: dense(block,n,r)
    count=0
    for a in range(m+1):
        for b in range(a,m+1):
            # Collect every scalar coefficient in HU-JRU for this monomial.
            Z=[[0]*(r+1) for _ in range(n)]
            for i,j in ([(a,b)] if a==b else [(a,b),(b,a)]):
                if H[i]:
                    for row,v in zip(Z,U[j]):
                        for k,x in enumerate(v): row[k]+=H[i]*x
                for u,v,c in J[i]:
                    for k,x in enumerate(U[j][R[v]]): Z[u][k]-=c*x
            require(all(not(x%5) for row in Z for x in row),'coefficient identity')
            count+=n*(r+1)
    return count

if __name__=='__main__':
    S=json.loads(Path(__file__).with_name('certificate_F5.json').read_text())
    print('F5 case (8,4,4). Seed rank 32. First jet rank 33. Verified scalar coefficients:',audit(S))
    bad=deepcopy(S)
    bad['J'][0][0][2]=2
    try: audit(bad)
    except ValueError as err:
        require(str(err)=='coefficient identity','wrong failure')
        print('Changing one entry of the certificate was detected.')
    else: raise ValueError('invalid certificate accepted')
    print('PASS')
