#include <iostream>
#include <vector>
#include <cassert>

using namespace std;
using Int=long long;
int n,c,b,mask,N,s; vector<int> l;
int rankm(int M){
 int rows[6]={},rk=0;
 for(;M;M>>=b){int x=M&((1<<b)-1);while(x){int i=__builtin_ctz(x);if(rows[i])x^=rows[i];else{rows[i]=x;rk++;break;}}}return rk;
}
// B(n) = numerator(n) / 2^tri(n). Fourier exponents combine to -tri(N).
int tri(int n){return n*(n+1)/2;}
Int numerator(int n){Int x=1;for(int i=1;i<=n;i++)x*=(1<<i)-1;return x;}
int firstL(int i,int r){return r>>(c-l[i]);}
bool valid(int M){
 for(int i=0;i<n-1;i++){
 int r=(M>>(b*i+c))&mask,a=(M>>(b*(i+1)))&mask;
 if(firstL(i,r)!=(a&((1<<l[i])-1)))return false;
 }return true;
}
// Return 2^c times the Fourier coefficient. The auxiliary space has size dividing 2^c.
Int weight(int M){
 int a=M&mask,sp=1;
 if(!s&&a)return 0;
 if(s&&a>=(1<<l[0]))return 0;
 for(int i=s;i<n;i++){
 int r=(M>>c)&mask;M>>=b;
 if(i==n-1){if(r)return 0;break;}
 if((r&((1<<(c-l[i]))-1))||firstL(i,r)!=(M&mask))return 0;
 int next=sp;for(int j=0;j<=mask;j++)if((sp>>j)&1)next|=1<<(j^r);
 sp=next;
 }
 if(!s)return 1<<c;
 int d=a<<(c-l[0]);
 if((sp>>d)&1)return (1<<c)/__builtin_popcount(sp);
 return 0;
}
int main(){
 int total=0;
 for(n=3;n<=5;n++)for(c=1;2*c<n;c++){
 b=2*c;mask=(1<<c)-1;
 for(int pattern=0;pattern<(1<<(n-1));pattern++){
 l.clear();for(int i=0;i<n-1;i++)l.push_back(c-((pattern>>i)&1));
 for(s=0;s<=1;s++){
 N=n-s;Int ok=0,all=0;
 for(int M=0;M<1<<(n*b);M++)if(valid(M)){
 if(!s){ok+=rankm(M)==b;all++;continue;}
 int R1=(M>>c)&mask;
 for(int Z=0;Z<(1<<N);Z++){
 int U=M>>b;
 for(int i=0;i<N;i++)if((Z>>i)&1)U^=R1<<(i*b+c);
 ok+=rankm(U)==b;all++;
 }}
 __int128 pred=0; Int A[6]={};
 for(int M=0;M<1<<(N*b);M++)if(Int t=weight(M)){
 int r=rankm(M);A[r]+=t;
 pred+=t*(r%2?-1:1)*numerator(N-r);
 }
 assert(pred*all==((__int128)numerator(N-b)*ok << (tri(N)+c-tri(N-b))));
 assert(A[1]==0);total++;
 }}}cout<<total<<" exact projected/unprojected Fourier checks passed."<<endl;
}
