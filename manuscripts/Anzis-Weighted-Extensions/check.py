"""Evaluate the analytic endpoint bounds exactly. Inputs are assumed to use a prime power q."""
from fractions import Fraction as F
from math import prod
import argparse

def evaluate(q,p,S,P=None):
    S=tuple(S)
    k=len(S)
    if not (q>=2 and 0<=p<k and k>=2 and S[0]==0 and all(x<y for x,y in zip(S,S[1:]))):
        raise ValueError("Use q >= 2, 0 <= p < k and k >= 2 strictly increasing starts beginning at zero")
    if P is not None and not (0<=P<=1):
        raise ValueError("The prefix probability must be between zero and one")
    t=F(1,q)
    V=1-t
    B=prod(1-t**i for i in range(1,k+1))
    y=S[-1]
    delta=y-S[-2]
    u=max(0,k-delta)
    cost=F(0)
    for h in range(u):
        a=p-1-h
        if a in S[:-1]:continue
        L=sum(i<a for i in S[:-1])
        cost+=t**(k-h-L)*min(V,(u-h)*t)
    w=[]
    for i in S[:-1]:
        if i<p:continue
        d=y-i
        earlier=[a for a in S if a<i and a+d in S]
        b=sum(a>=p for a in earlier)
        w.append(q**len(earlier)*t**(k+min(k,d))+(q**len(w)-q**b)*t**(2*k))
    shifted=suffix=F(0)
    for v in reversed(w):
        shifted=max(shifted,q*v+(q-1)*suffix)
        suffix+=v
    requiredP=min(B+t-shifted,(B+cost)/V)
    result={'B_k':B,'shifted lower bound on J':shifted,'degree upper bound on D':cost,
            'sufficient prefix probability':requiredP}
    if P is not None:
        J=max(shifted,t*(1-P)-cost)
        result.update({'J lower bound':J,'J needed':B-P+t,'Q lower bound':P-t+J,
                       'decision':'CERTIFIED' if P>=requiredP else 'UNDECIDED'})
    return result

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('q',type=int)
    parser.add_argument('p',type=int)
    parser.add_argument('starts',nargs='+',type=int)
    parser.add_argument('--prefix',type=F,help='exact prior full rank probability such as 41/64')
    args=parser.parse_args()
    for key,value in evaluate(args.q,args.p,args.starts,args.prefix).items():
        print(key,'=',value)

