// Exhaust all subspaces of M_3(F_2) up to row/column operations and transpose.
// Build with g++ -O3 -std=c++17 check_translates.cpp -o translates
#include <iostream>
#include <vector>
#include <array>
#include <cassert>
#include <algorithm>
using namespace std;
using Rows = array<int,9>;
int action[5][512], inv[512];
vector<bool> marked(1u<<29); // 9 pivot bits, at most 4*5 free bits
int canonical(Rows a,int k) {
    int n=0,pm=0;
    for(int bit=1;bit<512;bit*=2){
        int j=n;while(j<k&&!(a[j]&bit))j++;
        if(j==k)continue;
        swap(a[j],a[n]);pm|=bit;
        for(int i=0;i<k;i++)if(i!=n&&(a[i]&bit))a[i]^=a[n];
        n++;
    }
    assert(k==n);
    int code=pm,idx=9;
    for(int j=0;j<9;j++)if(!(pm>>j&1)){
        for(int i=0;i<k && (a[i]&-a[i])<(1<<j);i++)
            code|=((a[i]>>j)&1)<<idx++;
    }
    return code;
}
Rows decode(int code,int &k){
    Rows a={}; k=0;
    for(int j=0;j<9;j++)if(code>>j&1)a[k++]=1<<j;
    int idx=9;
    for(int j=0;j<9;j++)if(!(code>>j&1)){
        for(int i=0;i<k && (a[i]&-a[i])<(1<<j);i++)
            a[i]|=((code>>idx++)&1)<<j;
    }
    return a;
}
int main(){
 for(int x=0;x<512;x++){
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(x>>(3*i+j)&1){
       action[0][x]^=1<<(3*((i+1)%3)+j);
       action[1][x]^=1<<(3*i+(j+1)%3);
       action[4][x]^=1<<(3*j+i);
    }
    action[2][x]=x^((x&7)<<3); action[3][x]=x^((x&73)<<1);
    for(int j=0;j<3;j++)for(int t=0;t<3;t++)if(j!=t)
       inv[x]^=(x>>j)&(x>>(3+t))&(x>>(6+3-j-t))&1;
 }
 int total=0,good=0,full=0,objects=0;int delta[4]={};
 cout<<"dim  spaces  orbits  recoverable  degree3  degree2  degree1\n";
 for(int d=0;d<=9;d++){
  int orbit=0,g=0,ct=0,degree[4]={};
  for(int pm=0;pm<512;pm++)if(__builtin_popcount(pm)==d){
   int nf=0;for(int j=0;j<9;j++)if(!(pm>>j&1))nf+=__builtin_popcount(pm&((1<<j)-1));
   for(int bits=0;bits<(1<<nf);bits++){
    int c=pm|(bits<<9);ct++;if(marked[c])continue;
    orbit++; vector<int> work={c};marked[c]=true;
    for(size_t pos=0;pos<work.size();pos++){
      int k;Rows b=decode(work[pos],k);
      for(auto &tr:action){
       Rows u={};for(int j=0;j<k;j++)u[j]=tr[b[j]];
       int z=canonical(u,k);if(!marked[z]){marked[z]=true;work.push_back(z);}
      }
    }
    int k;Rows a=decode(c,k);assert(canonical(a,k)==c);
    int l[512]={};for(int b=1;b<(1<<k);b++)l[b]=l[b&(b-1)]^a[__builtin_ctz(b)];
    bool checked[512]={};int low=4,count=0;
    for(int s=0;s<512;s++)if(!checked[s]){
      int f[512]={};for(int j=0;j<(1<<k);j++){checked[s^l[j]]=true;f[j]=inv[s^l[j]];}
      for(int bit=1;bit<(1<<k);bit*=2)for(int j=0;j<(1<<k);j++)if(bit&j)f[j]^=f[j^bit];
      int deg=-1;for(int j=0;j<(1<<k);j++)if(f[j])deg=max(deg,__builtin_popcount(j));
      low=min(low,deg);count++;
    }
    assert(count==(1<<(9-k)));
    if(low>=0){g++;degree[low]++;delta[low]++;if(low<3){
       cerr<<"low="<<low<<" orbit="<<work.size()<<" basis row-major, least bit top left:";
       for(int j=0;j<k;j++)cerr<<" "<<a[j];
       cerr<<"\n";
    }}
   }
  }
  cout<<d<<" "<<ct<<" "<<orbit<<" "<<g<<" "<<degree[3]<<" "<<degree[2]<<" "<<degree[1]<<endl;
  total+=orbit;good+=g;full+=degree[3];objects+=ct;
 }
 cout<<"All "<<objects<<" "<<total<<" "<<good<<" "<<full<<" "<<delta[2]<<" "<<delta[1]<<endl;
}
