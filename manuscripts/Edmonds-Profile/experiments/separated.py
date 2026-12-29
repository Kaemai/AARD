"""Two ordered groups of H gain labels. Only their assignment changes."""
from check_feedback import Network, Field, require
from check_drives import function_rank, measured
from interleave import configure, design

def track(H):
    require(H>=4 and H%3==1, H)
    B=list(range(0,2*H,2))
    A=list(range(1,2*H,2))
    steps=[]
    for j in range(H):
        steps.append(B[j])
        if j+1<H: steps.extend(A)
    for j in range(H):
        steps.append(A[-1-j])
        if j+1<H: steps.extend(reversed(B))
    require(steps[:2]==[0,1],steps[:2])
    return steps[2:]

def check_words(H):
    m=2*H
    # Character modulo product by subtracting the last coordinate.
    a=[0]*m
    seen=set()
    for i in [0,1]+track(H):
        a[i]+=1
        sig=tuple((x-a[-1])%3 for x in a[:-1])
        require(sig not in seen, ('collision',H,i))
        seen.add(sig)
    require(a==[H]*m, a)

if __name__=="__main__":
    for H in range(4,62,3): check_words(H)
    print("Distinct nonempty prefix characters for 20 orders H=4,7,...,61")
    for H in range(4,20,3):
        m,h=2*H,H+1
        net=Network(m,h,Field(4))
        old=function_rank(net,False)
        configure(net,track(H))
        new=function_rank(net,False)
        require(old==4*m and new==m*h,(H,old,new))
        print("m=%2d h=%2d F4 ranks grouped=%d interleaved=%d"%(m,h,old,new))
        if H<=7:
            rows,sz,trials,_=design(net)
            count,got=measured(net,rows)
            require(count==new and got[1]==new,(H,count,got))
            print("Directly verified %d original solves, ranks=%s, %d prefix probes"%(count,got,trials))
    print("PASS")
