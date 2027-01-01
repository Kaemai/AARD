"""Extract exact numerator counts and loss decomposition from the joint histogram."""
from collections import Counter
from csv import reader
from pathlib import Path
from fractions import Fraction as F
raw=list(reader(Path(__file__).with_name("joint.csv").open()))
assert raw[0]==["r","rank2","rank3","stack","prefix","count"]
data=[tuple(map(int,z)) for z in raw[1:]]
def stats(r):
    n=2*r
    U=V=D=Q=P=J=N=0
    overlap=Counter()
    corank=Counter()
    for s,a,b,k,h,w in data:
        if s!=r:continue
        assert 0<=a<=r and 0<=b<=r and max(a,b)<=k<=a+b
        assert k-h in (0,1) and a<=h<=n-1 and w>0
        N+=w
        U+=w*(a==r)
        V+=w*(b==r)
        D+=w*(a==r and b==r)
        P+=w*(h==n-1)
        Q+=w*(k==n)
        if h==k and h<n-1:
            J+=w*2**(n-1-h)
        if a==b==r:overlap[a+b-k]+=w
        corank[n-k]+=w
    assert N==8**r and N==sum(corank.values())
    assert P+J==N//2+Q and Q==overlap[0] and D==sum(overlap.values())
    print(r,N,U,V,D,P,Q,J)
    if r==10:
        assert (P,Q,J)==(661449344,352939136,228360704)
        print("corank:",sorted(corank.items()))
        print("row intersection given both full (counts):",sorted(overlap.items()))
        print("Pr(both full):",F(D,N),float(F(D,N)))
        print("Pr(intersection zero | both full):",F(Q,D),float(F(Q,D)))
        print("portion of failures with both full:",F(D-Q,N-Q),float(F(D-Q,N-Q)))
if __name__=="__main__":
    print("pairs N full2 full3 both prefix square J_weight")
    for r in range(1,11):stats(r)
