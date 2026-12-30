// exact DP for Penney's game on permutations. prints, for each A (up to complement), K_B(1)/K_A(1) = odds of B, best replies.
// f_n = Pr[no A,B in first n]; pA_n = Pr[A first, at time n]. P_A(z)=F(z)K_A(z). K_A(1),K_B(1) from series division, truncated at N.
#include <vector>
#include <algorithm>
#include <numeric>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <string>
#include <tuple>
using namespace std; typedef long double D; int k,N;
vector<int> patrank(const vector<int>&v){vector<int>r(v.size());for(size_t i=0;i<v.size();i++){r[i]=1;for(size_t j=0;j<v.size();j++)r[i]+=v[j]<v[i];}return r;}
struct Res{D odds,KA,KB,tail;};
Res run(const vector<int>&A,const vector<int>&B){
  int m=k-1; vector<D>F(N+1),PA(N+1),PB(N+1); for(int n=0;n<k;n++)F[n]=1;
  // state: ranks (1..n) of last m entries, index base n+1.. use base N+1
  vector<size_t> pw(m+1,1); for(int i=1;i<=m;i++)pw[i]=pw[i-1]*(N+1);
  vector<D> cur(pw[m],0),nx; {vector<int>p(m);iota(p.begin(),p.end(),1);D c=1;for(int i=1;i<=m;i++)c/=i;do{size_t x=0;for(int i=0;i<m;i++)x=x*(N+1)+p[i];cur[x]=c;}while(next_permutation(p.begin(),p.end()));}
  vector<int> ia(k),ib(k); for(int i=0;i<k;i++){ia[A[i]-1]=i;ib[B[i]-1]=i;}
  vector<int> r(k);
  for(int n=m;n<N;n++){ nx.assign(pw[m],0); D ta=0,tb=0,tot=0; 
    vector<int> s(m,1); // iterate over all tuples in 1..n
    while(true){ size_t x=0;for(int i=0;i<m;i++)x=x*(N+1)+s[i]; D c=cur[x]; if(c!=0){ c/=(n+1);
        for(int q=1;q<=n+1;q++){ for(int i=0;i<m;i++)r[i]=s[i]+(s[i]>=q); r[m]=q; bool a=true,b=true; for(int i=0;i+1<k&&(a||b);i++){a=a&&r[ia[i]]<r[ia[i+1]];b=b&&r[ib[i]]<r[ib[i+1]];}
          if(a)ta+=c; else if(b)tb+=c; else {size_t y=0;for(int i=1;i<k;i++)y=y*(N+1)+r[i];nx[y]+=c;tot+=c;} } }
      int i=m-1; while(i>=0&&s[i]==n)s[i--]=1; if(i<0)break; s[i]++; }
    cur.swap(nx); PA[n+1]=ta;PB[n+1]=tb;F[n+1]=tot; }
  auto div=[&](vector<D>&P){vector<D>K(N+1,0);for(int n=0;n<=N;n++){D v=P[n];for(int j=0;j<n;j++)v-=K[j]*F[n-j];K[n]=v;}return K;};
  auto KA=div(PA),KB=div(PB); D a=0,b=0;for(int n=0;n<=N;n++){a+=KA[n];b+=KB[n];} return {b/a,a,b,fabsl(KA[N])+fabsl(KB[N])}; }
D CC[40][40];
D Nxy(const vector<int>&X,const vector<int>&Y,int j){ int m=k-j; for(int a=0;a<m;a++)for(int b=a+1;b<m;b++) if((X[j+a]<X[j+b])!=(Y[a]<Y[b])) return 0;
  vector<int>u(k+1,0),v(k+1,0); for(int i=0;i<j;i++){int g=0;for(int a=0;a<m;a++)g+=X[j+a]<X[i];u[g]++;} for(int i=m;i<k;i++){int g=0;for(int a=0;a<m;a++)g+=Y[a]<Y[i];v[g]++;} D p=1;for(int g=0;g<=m;g++)p*=CC[u[g]+v[g]][u[g]]; return p; }
// majorant of Pr[the n letters are covered by a chain of overlapping A/B and end with X], summed over n>N
D tailb(const vector<int>&A,const vector<int>&B,const vector<int>&X){ int M=N+400*k; vector<D>v(M+1,0); D f=1;for(int i=2;i<=k;i++)f/=i; v[k]=f; D r=f; for(int j=1;j<k;j++){ r/=(k+j); v[k+j]=(Nxy(A,X,j)+Nxy(B,X,j))*r; } for(int n=2*k;n<=M;n++)for(int g=0;g<=k-2;g++)if(n-k-g>=k)v[n]+=2*f*v[n-k-g]; D s=0;for(int n=N+1;n<=M;n++)s+=v[n]; return s*(1+1e-9L)+1e-15L; }
int main(int c,char**v){ k=atoi(v[1]);N=atoi(v[2]); for(int n=0;n<40;n++){CC[n][0]=1;for(int i=1;i<=n;i++)CC[n][i]=CC[n-1][i-1]+(i<n?CC[n-1][i]:0);} vector<int>A;for(char*q=v[3];*q;q++)A.push_back(*q-'0'); for(int i=4;i<c;i++){vector<int>B;for(char*q=v[i];*q;q++)B.push_back(*q-'0'); auto r=run(A,B); D ta=tailb(A,B,A),tb=tailb(A,B,B); printf("A=%s B=%s odds in [%.7Lf, %.7Lf]\n",v[3],v[i],(r.KB-tb)/(r.KA+ta),(r.KB+tb)/(r.KA-ta)); fflush(stdout);} }
