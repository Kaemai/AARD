// Direct checks in the original h-coordinates, without a hook reduction.
// g++ -std=c++17 -O3 check_windows.cpp -o windows
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <cstdint>
#include <map>
#include <vector>
using namespace std;
int rank_of(int h, const vector<int> &endpoints, int width, int columns=-1){
 int pivot[24]={}, rank=0;
 for(int e:endpoints){
    int word=((uint64_t(h)<<width)>>(e+1))&((1<<width)-1)&columns;
    while(word){
        int col=__builtin_ctz(word);
        if(!pivot[col]){pivot[col]=word;rank++;break;}
        word^=pivot[col];
    }
 }
 return rank;
}
vector<int> ends(vector<int> parts){
  reverse(parts.begin(),parts.end());
  for(unsigned i=0;i<parts.size();i++)parts[i]+=i;
  return parts;
}
int main(){
 auto A=ends({6,4,3,1}),B=ends({6,5,3,1});
 for(int mask=1;mask<=15;mask++){
   int a[5]={},b[5]={};
   for(int h=1;h<1024;h+=2){a[rank_of(h,A,4,mask)]++;b[rank_of(h,B,4,mask)]++;}
   if(mask<15){for(int r=0;r<5;r++)assert(a[r]==b[r]);}
   else{cout<<"14 marginal laws agree; full ranks "<<a[4]<<" and "<<b[4]<<" of 512\n";
        assert(b[4]-a[4]==8);}
 }
 auto C=ends({6,3,3,2,1});
 int ok=0;for(int h=1;h<2048;h+=2)ok+=rank_of(h,C,5)==5;
 cout<<"(6,3,3,2,1), binary successes "<<ok<<" / 1024\n";assert(ok==320);
 // Alternating arms and legs 0,2,5,7,10. E = [0,11) minus 10-A, plus 11+A.
 vector<int>E;for(int e=0;e<11;e++)if(e%5!=0 && e%5!=3)E.push_back(e);
 for(int a:{0,2,5,7,10})E.push_back(11+a);
 auto shortE=E;for(int e:E)if(e>=5)shortE.push_back(e-5);
 int total=1<<21,success=0,g2=0,g3=0, M0=0,M1=0;
 map<pair<int,int>,int> hist;
 for(int x=0;x<total;x++){
    int h=1+2*x, n0=11-rank_of(h,E,11), n1=6-rank_of(h,shortE,6);
    assert(n0>=n1);hist[{n0,n1}]++;
    success+=!n0;g2+=n0-n1>=2;g3+=n0-n1>=3;
    M0+=(1<<n0)-1; M1+=(1<<n1)-1;
 }
 cout<<"m=2, q=2, total "<<total<<", success "<<success<<", r>=2 "<<g2<<", r>=3 "<<g3<<"\n";
 cout<<"nu0 nu1 count\n";for(auto c:hist)cout<<c.first.first<<" "<<c.first.second<<" "<<c.second<<"\n";
 assert(M0*32==total*31 && M1*512==total*7);
 assert(success==637*1024 && g2==7386*32 && g3==259*32);
 cout<<"PASS\n";
}
