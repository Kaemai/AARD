// Joint ranks of both coefficient lists, their stack and the penultimate prefix.
#include <iostream>
#include <cstdint>
#include <cassert>
#include <cstdlib>
#include <omp.h>
using W=uint64_t;
struct Basis{
    unsigned b[32]={};
    int rank=0;
    int push(unsigned x){
        while(x){
            int i=31-__builtin_clz(x);
            if(!b[i]){b[i]=x;rank++;return i;}
            x^=b[i];
        }
        return -1;
    }
    void pop(int i){ if(i>=0){b[i]=0;rank--;}}
};
using Table=W[12][12][24][2];
struct Search{
    Table count={};
    Basis U,V,K;
    int r; unsigned mask;
    Search(int n):r(n),mask((1u<<(2*n))-1){}
    void visit(int s,W tape,int seed,int depth){
        int low=s<depth?(seed>>(3*s))&7:0;
        int high=s<depth?low+1:8;
        for(int code=low;code<high;++code){
            W z=(tape<<4)|((s==0)?8:0)|code;
            unsigned x=(z>>1)&mask,y=z&mask;
            int i=U.push(x), j=V.push(y), k=K.push(x);
            int b=K.push(y);
            if(s+1==r)++count[U.rank][V.rank][K.rank][b>=0];
            else visit(s+1,z,seed,depth);
            K.pop(b);K.pop(k);V.pop(j);U.pop(i);
        }
    }
};
int main(int argc,char**argv){
    int end=argc>1?atoi(argv[1]):10;assert(1<=end&&end<=11);
    std::cout<<"r,rank2,rank3,stack,prefix,count\n";
    for(int r=1;r<=end;++r){
        Table total={};
        int h=r<4?r:4;
        #pragma omp parallel
        {
            Search S(r);
            #pragma omp for schedule(static)
            for(int k=0;k<(1<<(3*h));++k) S.visit(0,0,k,h);
            #pragma omp critical
            {
                for(int i=0;i<=r;++i)for(int j=0;j<=r;++j)
                for(int k=0;k<=2*r;++k)for(int b=0;b<2;++b)
                    total[i][j][k][b]+=S.count[i][j][k][b];
            }
        }
        W N=0;
        for(int i=0;i<=r;++i)for(int j=0;j<=r;++j)
        for(int k=0;k<=2*r;++k)for(int b=0;b<2;++b)if(W z=total[i][j][k][b]){
            N+=z;std::cout<<r<<","<<i<<","<<j<<","<<k<<","<<k-b<<","<<z<<"\n";
        }
        assert(N==(W(1)<<(3*r)));std::cout.flush();
    }
}
