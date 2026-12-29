// Three coupled binary blocks. Reconstruct all necessary two-copy tests.
// g++ -O3 -std=c++17 check_scc.cpp -o scc
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=unsigned long long;
int L[16],rep[512],deter[512],inv[512],mul[512][512];
int det6(int a,int b,int p,int r){
  int rows[6];for(int i=0;i<3;i++){
    rows[i]=(a>>(3*i)&7)|((p>>(3*i)&7)<<3);
    rows[i+3]=(r>>(3*i)&7)|((b>>(3*i)&7)<<3);
  }
  for(int i=0;i<6;i++){
    int j=i;while(j<6 && !(rows[j]>>i&1))j++;
    if(j==6)return 0;
    swap(rows[i],rows[j]);for(int t=i+1;t<6;t++)if(rows[t]>>i&1)rows[t]^=rows[i];
  }
  return 1;
}
int main(){
 int gen[]={401,194,100,120};for(int x=1;x<16;x++)L[x]=L[x&(x-1)]^gen[__builtin_ctz(x)];
 vector<int> reps;
 for(int a=0;a<512;a++){
    rep[a]=a;for(int b:L)rep[a]=min(rep[a],a^b);
    if(rep[a]==a)reps.push_back(a);
    for(int b=0;b<512;b++){
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++)
         if((a>>(3*i+k))&(b>>(3*k+j))&1)mul[a][b]^=1<<(3*i+j);
        if(mul[a][b]==273)inv[a]=b;
    }
    deter[a]=inv[a]!=0;
 }
 assert(reps.size()==32);
 for(int v=1;v<8;v++)for(int w=1;w<8;w++){int a=0;for(int j=0;j<3;j++)if(v>>j&1)a|=w<<(3*j);assert(rep[a]);}
 assert(reps.back()<64);
 int masks[]={3,5,6,9,10,12};
 // Quadratic parts of one block, encoded in six bits.
 int quad[512]={};
 for(int a:reps){
   int h=0;for(int m:masks){
     int v=0;for(int x=m;;x=(x-1)&m){v^=deter[a^L[x]];if(!x)break;}
     quad[a]|=v<<h++;
   }
   assert((quad[a]==0)==(a==0));
 }
 map<U,vector<pair<int,int>>> targets;
 for(int a:reps)for(int b:reps){
    U e=0;for(int j=0;j<6;j++)if(quad[a]>>j&1)e|=U(quad[b])<<(6*j);
    targets[e].emplace_back(a,b);
 }
 // With off-diagonal blocks p,r only bidegree (2,2) can exceed degree 3.
 // Its coupling part is bilinear in p and r, so tabulate just 9*9 masks.
 U cross[9][9]={};
 for(int i=0;i<9;i++)for(int j=0;j<9;j++){
    int h=0; for(int m:masks)for(int n:masks){
       int v=0;for(int x=0;x<16;x++)if(!(x&~m))for(int y=0;y<16;y++)if(!(y&~n))
          v^=det6(L[x],L[y],1<<i,1<<j);
       cross[i][j]|=U(v)<<h++;
    }
 }
 int low[512][512]={};long cnt[5]={};map<U,pair<int,int>> byc;
 for(int p=0;p<512;p++)for(int r=0;r<512;r++){
    U e=0;for(int i=p;i;i&=i-1)for(int j=r;j;j&=j-1)e^=cross[__builtin_ctz(i)][__builtin_ctz(j)];
    auto it=targets.find(e);if(it==targets.end())continue;
    for(auto ab:it->second){
       auto [a,b]=ab;if(p&&r){assert(!low[p][r] && a && b);low[p][r]=1+64*a+b;}
       int f[256];for(int s=0;s<256;s++)f[s]=det6(a^L[s&15],b^L[s>>4],p,r);
       for(int bit=1;bit<256;bit*=2)for(int j=0;j<256;j++)if(j&bit)f[j]^=f[j^bit];
       int deg=-1,idx=0;U cubic=0;
       for(int j=0;j<256;j++){
         int wt=__builtin_popcount(j);
         if(f[j])deg=max(deg,wt);
         if(wt==3)cubic|=U(f[j])<<idx++;
       }
       assert(deg==2||deg==3);cnt[deg]++;
       assert((deg==2)==(a==0&&b==0&&(!p||!r)));
       if(deg==3){auto [it0,added]=byc.emplace(cubic,ab);assert(it0->second==ab);}
    }
 }
 cout<<"Two-copy translates: "<<(512LL*512*32*32)<<", low degree "<<cnt[2]+cnt[3]
     <<", degree 2 "<<cnt[2]<<", degree 3 "<<cnt[3]<<", distinct nonzero cubics "<<byc.size()<<"\n";
 // Return a correction coset if constant over the invertible choices, else -1.
 auto constant_coset=[&](int a,int p,int r){
     int c=-1;
     for (int x:L) if(inv[x^a]){
         int w=rep[mul[mul[p][inv[x^a]]][r]];
         if(c>=0 && w!=c)return -1;
         c=w;
     }
     return c;
 };

 // Store the arrow A to B first. The correction at B after eliminating A is (B to A) inv(A) (A to B).
 struct Pair{int p,r;};vector<Pair> E[64][64];vector<int> iv[64];
 for(int a:reps){for(int x:L)if(inv[a^x])iv[a].push_back(inv[a^x]);
 for(int p=1;p<512;p++)for(int r=1;r<512;r++)if(constant_coset(a,r,p)>=0)
 for(int b:reps)if(constant_coset(b,p,r)>=0)E[a][b].push_back({p,r});}
 // In order (A,B,C), edges are p=A to B, r=B to A, q=B to C, s=C to B, t=A to C, u=C to A.
 auto test=[&](int a,int b,int c,int p,int r,int q,int s,int t,int u){
   for(int v:iv[a]){
    int d=rep[b^mul[mul[r][v]][p]],e=rep[c^mul[mul[u][v]][t]], f=q^mul[mul[r][v]][t],g=s^mul[mul[u][v]][p];
    if(f&&g?(low[f][g]!=1+64*d+e):(d&&e))return false;}
   return true;
 };
long long npair=0;
 for(int a:reps) for(int b:reps)npair+=E[a][b].size();
 assert(npair==7683);
 cout<<"Bidirectional pairs "<<npair<<"\n";
 long long counts[3]={},degrees[10]={};
 for(int a:reps)for(int b:reps)for(int c:reps)
 for(auto [p,r]:E[a][b])for(auto [q,s]:E[b][c]){
   auto check=[&](int t,int u){
    if(!test(a,b,c,p,r,q,s,t,u)||!test(c,a,b,u,t,p,r,s,q)||!test(b,c,a,q,s,u,t,r,p))return;
    counts[!!t+!!u]++;
    int table[4096];
    for(int m=0;m<4096;m++){
     int w[3][3]={{a^L[m&15],p,t},{r,b^L[(m>>4)&15],q},{u,s,c^L[m>>8]}};
     int base[10]={};table[m]=1;
     for(int i=0;i<3;i++)for(int j=0;j<3;j++){
      int row=0;
      for(int k=0;k<3;k++)row|=((w[i][k]>>(3*j))&7)<<(3*k);
      while(row){int bit=__builtin_ctz(row);if(!base[bit]){base[bit]=row;break;}row^=base[bit];}
      if(!row)table[m]=0;
     }
    }
    for(int b0=1;b0<4096;b0*=2)for(int m=0;m<4096;m++)if(m&b0)table[m]^=table[m^b0];
    int deg=-1;for(int m=0;m<4096;m++)if(table[m])deg=max(deg,__builtin_popcount(m));
    assert(deg>3);degrees[deg]++;
   };
   for(int t=0;t<512;t++)check(t,0);
   for(auto [t,u]:E[a][c]) check(t,u);
 }
 assert(counts[0]==108 && counts[1]==1728 && counts[2]==4293);
 assert(degrees[4]==27 && degrees[5]==5805 && degrees[6]==297);
 cout<<"By third-pair edge count: ";for(auto z:counts)cout<<z<<" ";cout<<"\nBy degree: ";for(int i=4;i<=9;i++)cout<<i<<"="<<degrees[i]<<" ";cout<<"\n";
}
