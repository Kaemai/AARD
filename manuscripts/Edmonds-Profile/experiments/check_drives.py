"""Two source choices for exactly the same state transition matrix.
Check by direct solution, independent polynomial-function rank and diagonal trials.
"""
from itertools import product
from random import Random
from check_feedback import Network, Field, rank, eliminate, require

class Binary(Field):
    def __init__(self,q):
        self.q=q
        mod={8:11,16:19}[q]
        def multiply(a,b):
            v=0
            while b:
                if b&1: v^=a
                a<<=1
                if a&q: a^=mod
                b>>=1
            return v
        self.add=[[a^b for b in range(q)] for a in range(q)]
        self.mul=[[multiply(a,b) for b in range(q)] for a in range(q)]
        self.neg=list(range(q))
        self.inv=[None]+[row.index(1) for row in self.mul[1:]]

def design(net,points):
    piv={}; F=net.F; ylist=[]
    for y in points:
        a,b=both(net,y)
        if b is None: continue
        while b:
            j=min(b)
            if j not in piv:
                piv[j]={k:F.mul[F.inv[b[j]]][t] for k,t in b.items()}
                ylist.append(y)
                break
            c=F.neg[b[j]]
            for k,t in piv[j].items():
                v=F.add[b.get(k,0)][F.mul[c][t]]
                if v: b[k]=v
                else: b.pop(k,None)
        if len(piv)==net.n: break
    require(len(ylist)==net.n and measured(net,ylist)[1][1]==net.n,'calibration design')
    return ylist

def nums(net,common):
    # Each component of (det D) f is a list of signed monomials.
    # The exponent tuple records how often the corresponding label occurs.
    m,h=net.m,net.h
    e=[tuple(int(i==j) for j in range(m)) for i in range(m)]
    def plus(a,b): return tuple(j+k for j,k in zip(a,b))
    P=(1,)*m
    def times(a,k): return tuple(j*k for j in a)
    R=times(P,h-1)
    p=plus(e[0],e[1])
    w=[tuple(int(i<k) for i in range(m)) for k in range(3,m+1)]
    if common:
        return [[(1,a),(1,plus(a,R))] for a in [e[0],p,e[1],p]+w]+[[] for _ in range(net.n-m-2)]
    rows=[[(1,a)] for a in [e[0],plus(p,P),plus(e[1],P),p]+w]
    a=p
    for v in net.labels[m+2:]:
        a=plus(a,e[v])
        rows.append([(-1,a),(1,plus(a,P))])
    return rows

def function_rank(net,common):
    # Clear the denominator and mask the pole set by multiplying once more
    # by the determinant. Reduce modulo x_i^q-x_i. No enumeration needed.
    q,m,h,F=net.F.q,net.m,net.h,net.F
    mask=[(1,0),(-1,1),(1,h-1),(-1,h)]
    entries=nums(net,common)
    mons={}; rows=[]
    for entry in entries:
        row={}
        for a,t in entry:
            for b,d in mask:
                power=tuple(0 if k+d==0 else 1+(k+d-1)%(q-1) for k in t)
                i=mons.setdefault(power,len(mons))
                c=1 if a*b==1 else F.neg[1]
                row[i]=F.add[row.get(i,0)][c]
        rows.append({i:v for i,v in row.items() if v})
    return rank(rows,len(mons),F)

def both(net,y):
    F,n,m=net.F,net.n,net.m
    A=net.pencil(y)[:-1]; mul,add,neg=F.mul,F.add,F.neg
    P=1
    for x in y: P=mul[P][x]
    delta=mul[add[1][neg[P]]][add[1][F.power(P,net.h-1)]]
    out=[]
    for common in (True,False):
        rows=[{j:c for j,c in row.items() if j!=n} for row in A]
        if y[0]: rows[0][n]=y[0]
        if common and y[1]: rows[2][n]=y[1]
        _,det,z=eliminate(rows,n,F,solve=True)
        require(det==delta,'determinant')
        if not det: out.append(None); continue
        den=add[1][neg[P]] if common else det
        inv=F.inv[den]
        u=mul[y[0]][inv]
        v=mul[y[1]][inv if common else mul[inv][P]]
        w=mul[y[1]][u]
        expected=[u,mul[y[0]][v],v,w]
        for t in y[2:]:
            w=mul[w][t]
            expected.append(w)
        H=add[expected[1]][neg[expected[3]]]
        for j in net.labels[m+2:]:
            H=mul[H][y[j]]
            expected.append(H)
        require(expected==z,('state discrepancy',common,y))
        if common:
            require(z[1]==z[3] and not any(z[m+2:]),'reduced realization')
        out.append({j:c for j,c in enumerate(z) if c})
    return out

def measured(net,points):
    samples=[[],[]]; regular=0
    for y in points:
        a,b=both(net,y)
        if a is None: continue
        regular+=1
        samples[0].append(a); samples[1].append(b)
    return regular,[rank(s,net.n,net.F) for s in samples]

def main():
    rng=Random(4080)
    print('m=h=8 | dimensions in order: equal input, u only')
    for q in (2,3,4,5,7,8,9,11,13,16,17,101):
        net=Network(8,8,Binary(q) if q in (8,16) else Field(q))
        r=[function_rank(net,x) for x in (True,False)]
        if q<=3:
            reg,actual=measured(net,product(range(q),repeat=8))
            require(r==actual,('exhaustive check',q))
            kind='all settings'
        else:
            # bias toward both full support and missing gains
            rnd=[tuple(rng.randrange(start,q) for _ in range(8)) for start in (0,1) for _ in range(230)]
            reg,actual=measured(net,rnd)
            require(all(a<=b for a,b in zip(actual,r)),('sample lower bound',q))
            kind='460 seeded'
        print('q=%3d  function rank=%s  %s regular=%d  sample ranks=%s'%(q,r,kind,reg,actual))
        if q in (9,16):
            from pathlib import Path
            points=design(net,rnd)
            csv='y1,y2,y3,y4,y5,y6,y7,y8' + chr(10)+''.join(','.join(map(str,y))+chr(10) for y in points)
            file=Path('design_F'+str(q)+'.csv')
            if file.exists(): require(file.read_text()==csv,'design file')
            else: file.write_text(csv)
            print('  64-row single-input design verified')
        if q==101:
            values=[t for t in range(1,q) if pow(t,8,q)!=1 and pow(t,56,q)!=q-1]
            require(len(values)==96,'regular diagonal count')
            t,ranks=measured(net,[(a,)*8 for a in values[:64]])
            require(t==64 and ranks==[8,64],'diagonal rank')
            print('F101, nonzero regular diagonal choices=96, first 64 settings: ranks',ranks)
    for m,h in product(range(3,9),repeat=2):
        net=Network(m,h,Field(101))
        require(function_rank(net,True)==m+1,'first span')
        require(function_rank(net,False)==m*h,'second span')
        for _ in range(15): both(net,[rng.randrange(101) for _ in range(m)])
    print('36 size pairs over F101, 540 additional settings, both inputs checked')
    print('PASS')

if __name__=='__main__': main()
