// odds of B against A from the exact cluster identity:  P(B first)/P(A first) = K_B/K_A,
// k! K_X = 1 - sum_{j=1}^{k-1} N(j) * k!/(k+j)!  + (terms j>=k),  N(j) = #perms of k+j with A or B at 1, X at j+1, and no A/B in between.
#include <vector>
#include <algorithm>
#include <numeric>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <cmath>
using namespace std; int k; typedef vector<int> P;
P st(const P&v,int a,int b){P r(b-a);for(int i=a;i<b;i++){int c=1;for(int j=a;j<b;j++)c+=v[j]<v[i];r[i-a]=c;}return r;}
struct Cnt{ const P*A,*B; int j; long long tot;
  // w = relative order kept as real ranks in vector
  static bool occ(const vector<int>&w,int s,const P&X){ int k=X.size(); static vector<int> inv; inv.assign(k,0); for(int i=0;i<k;i++)inv[X[i]-1]=i; for(int i=0;i+1<k;i++)if(w[s+inv[i]]>w[s+inv[i+1]])return false; return true;}
  void rec(vector<int>&w,int t,const P&Y){ // t new entries placed; Y must sit at positions j..j+k-1 (0-based)
    if(t==j){ tot++; return; }
    int pos=k+t, y=pos-j; int lo=0,hi=pos; // new rank = r+1 where r elements below ; constraint against entries j..pos-1
    for(int i=j;i<pos;i++){ if(Y[i-j]<Y[y]) lo=max(lo,w[i]); else hi=min(hi,w[i]-1); }
    for(int r=lo;r<=hi;r++){ vector<int> v(w); for(auto&z:v)if(z>r)z++; v.push_back(r+1); int s=t+1; if(s<j){ if(occ(v,s,*A)||occ(v,s,*B))continue; } rec(v,t+1,Y);} }
  long long count(const P&X,const P&Y,int jj){ j=jj; if(st(X,j,k)!=st(Y,0,k-j))return 0; tot=0; vector<int>w(X); rec(w,0,Y); return tot; } };
void KK(const P&A,const P&B,int J,double&a,double&b,vector<long long>*na=0,vector<long long>*nb=0){ Cnt c; c.A=&A;c.B=&B; a=b=1; double f=1; for(int j=1;j<=min(J,k-1);j++){ f/=(k+j); long long x=c.count(A,A,j)+c.count(B,A,j), y=c.count(A,B,j)+c.count(B,B,j); a-=x*f;b-=y*f; if(na){na->push_back(x);nb->push_back(y);} } }
string S(const P&x){string s;for(int y:x)s+=y<10?char('0'+y):char('a'+y-10);return s;}
int main(int c,char**v){ k=atoi(v[1]);int J=atoi(v[2]);
  if(c>3){ P A;for(char*q=v[3];*q;q++)A.push_back(*q<='9'?*q-'0':*q-'a'+10); P h=st(A,0,k-1); vector<pair<double,P>>R; for(int b=1;b<=k;b++){P B(k);B[0]=b;for(int i=0;i<k-1;i++)B[i+1]=h[i]+(h[i]>=b); if(B==A)continue; double x,y;KK(A,B,J,x,y);R.push_back({y/x,B});} sort(R.rbegin(),R.rend()); for(auto&r:R){ vector<long long>na,nb;double x,y;KK(A,r.second,J,x,y,&na,&nb); printf("  %s %.7f  K_A terms",S(r.second).c_str(),r.first);for(auto z:na)printf(" %lld",z);printf(" | K_B terms");for(auto z:nb)printf(" %lld",z);puts("");} return 0; }
  P A(k);iota(A.begin(),A.end(),1); long long n=0,ex=0; double worst=9; P wa;
  do{ if(2*A[0]>k+1)break; P co(k);for(int i=0;i<k;i++)co[i]=k+1-A[i]; if(co<A)continue; n++; P h=st(A,0,k-1); double best=0,rot=0,oth=0;P bb; for(int b=1;b<=k;b++){P B(k);B[0]=b;for(int i=0;i<k-1;i++)B[i+1]=h[i]+(h[i]>=b); if(B==A)continue; double x,y;KK(A,B,J,x,y);double o=y/x; if(b==A[k-1])rot=o;else if(o>oth)oth=o; if(o>best){best=o;bb=B;} }
    if(rot<best){ex++;printf("exception %s rot %.6f best %s %.6f\n",S(A).c_str(),rot,S(bb).c_str(),best);} else if(rot/oth<worst){worst=rot/oth;wa=A;} }while(next_permutation(A.begin(),A.end()));
  printf("k=%d patterns %lld exceptions %lld; closest non-exception %s ratio %.5f  (x=1/(k+1)=%.4f)\n",k,n,ex,S(wa).c_str(),worst,1./(k+1)); }
