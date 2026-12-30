// Rigorous bounds.  k!K_X = 1 - sum_{j=1}^{k-1} N°(j) r_j + err,  r_j = k!/(k+j)!,  |err| <= del_X = q/(1-q) * (1+sum_j (N_AX(j)+N_BX(j)) r_j), q=2(k-1)/k!.
// N_XY(j) = number of orders of k+j letters with X first and Y last = product over gaps of binomials (0 if the overlap patterns differ).
#include <vector>
#include <algorithm>
#include <numeric>
#include <cstdio>
#include <cstdlib>
#include <string>
using namespace std; typedef vector<int> P; typedef long double D; int k; D C[64][64], r_[64], q;
D N(const P&X,const P&Y,int j){ int m=k-j; // X[j..k) vs Y[0..m)
  for(int a=0;a<m;a++)for(int b=a+1;b<m;b++) if((X[j+a]<X[j+b])!=(Y[a]<Y[b])) return 0;
  int u[64]={0},v[64]={0}; for(int i=0;i<j;i++){int g=0;for(int a=0;a<m;a++)g+=X[j+a]<X[i];u[g]++;} for(int i=m;i<k;i++){int g=0;for(int a=0;a<m;a++)g+=Y[a]<Y[i];v[g]++;} D p=1;for(int g=0;g<=m;g++)p*=C[u[g]+v[g]][u[g]]; return p; }
string S(const P&x){string s;for(int y:x)s+=y<10?char('0'+y):char('a'+y-10);return s;}
bool same(const P&X,int a,const P&Y,int b,int m){for(int i=0;i<m;i++)for(int l=i+1;l<m;l++)if((X[a+i]<X[a+l])!=(Y[b+i]<Y[b+l]))return false;return true;}
// lower bound for the odds of R(A), upper bounds for others
struct Out{D lo,near_,far_;P w;};
Out check(const P&A){ P R(1,A[k-1]);R.insert(R.end(),A.begin(),A.end()-1); D sa=0,sr=0,a1=N(A,A,1); for(int j=1;j<k;j++){ sr+=(N(A,R,j)+N(R,R,j))*r_[j]; sa+=(N(A,A,j)+N(R,A,j))*r_[j]; }
  D e=q/(1-q); Out o; D up=1-(a1+2)*r_[1]+e*(1+sa); o.lo=(1-sr-e*(1+sr))/up; o.near_=0; D aa=0; for(int j=1;j<k;j++)aa+=N(A,A,j)*r_[j];
  P h(A.begin(),A.end()-1); {P t=h;for(int i=0;i<k-1;i++){int c=1;for(int l=0;l<k-1;l++)c+=t[l]<t[i];h[i]=c;}}
  for(int b=1;b<=k;b++){ if(b==A[k-1])continue; P B(k);B[0]=b;for(int i=0;i<k-1;i++)B[i+1]=h[i]+(h[i]>=b); if(B==A)continue; D s=aa,t=0; for(int j=1;j<k;j++){s+=N(B,A,j)*r_[j];t+=(N(A,B,j)+N(B,B,j))*r_[j];} D den=1-s-e*(1+s); D od=den<=0?1e9:(1-N(A,B,1)*r_[1]-N(B,B,1)*r_[1]+e*(1+t))/den; if(od>o.near_){o.near_=od;o.w=B;} }
  D s=aa,t=0; for(int j=1;j<k;j++){ if(j>1)s+=C[2*j][j]*r_[j]; t+=2*C[2*j][j]*r_[j]; } D den=1-s-e*(1+s); o.far_=den<=0?1e9:(1+e*(1+t))/den; return o; }
void init(int kk){k=kk; for(int n=0;n<64;n++){C[n][0]=1;for(int i=1;i<=n;i++)C[n][i]=C[n-1][i-1]+(i<n?C[n-1][i]:0);} D f=1;for(int i=2;i<=k;i++)f*=i; q=2*(k-1)/f; r_[0]=1;for(int j=1;j<k;j++)r_[j]=r_[j-1]/(k+j); }
bool exceptional(const P&A){ P R(1,A[k-1]);R.insert(R.end(),A.begin(),A.end()-1); return N(R,R,1)>0||N(A,R,1)>0; }
// all A in S_k with st(A[s+1..k]) = st(A[1..k-s]); this property passes to prefixes, so grow one letter at a time
vector<P> grow(int kk,int s){ vector<P> cur(1,P(1,1)); for(int n=2;n<=kk;n++){ vector<P> nx; for(auto&A:cur)for(int b=1;b<=n;b++){ P B; for(int a:A)B.push_back(a+(a>=b)); B.push_back(b); if(n<=s||same(B,s,B,0,n-s))nx.push_back(B); } cur.swap(nx); } return cur; }
int main(int c,char**v){ int mode=atoi(v[1]); if(mode==1){ init(atoi(v[2])); P A(k);iota(A.begin(),A.end(),1); long long n=0,bn=0,bf=0,ex=0; D w1=9,w2=9; P a1,a2; do{ P co(k);for(int i=0;i<k;i++)co[i]=k+1-A[i]; if(co<A)continue; n++; if(exceptional(A)){ex++;printf("exceptional %s\n",S(A).c_str());continue;} Out o=check(A); if(o.lo/o.near_<w1){w1=o.lo/o.near_;a1=A;} if(o.lo/o.far_<w2){w2=o.lo/o.far_;a2=A;} if(o.lo<=o.near_*(1+1e-9L)){bn++; if(bn<=12)printf("near undecided %s vs %s %.5Lf %.5Lf\n",S(A).c_str(),S(o.w).c_str(),o.lo,o.near_);} if(o.lo<=o.far_*(1+1e-9L)){bf++; if(bf<=5)printf("far undecided %s %.5Lf %.5Lf\n",S(A).c_str(),o.lo,o.far_);} }while(next_permutation(A.begin(),A.end()));
    printf("k=%d classes %lld exceptional %lld | near undecided %lld (worst ratio %.5Lf at %s) | far undecided %lld (worst %.5Lf at %s)\n",k,n,ex,bn,w1,S(a1).c_str(),bf,w2,S(a2).c_str()); }
  else for(int kk=atoi(v[2]);kk<=atoi(v[3]);kk++){ init(kk); vector<P> sp=grow(k,2); size_t s1=sp.size(); // sigma over sigma, shift 2
      for(auto&A:grow(k,3)){ P R(1,A[k-1]);R.insert(R.end(),A.begin(),A.end()-1); if(same(A,2,R,0,k-2))sp.push_back(A);} size_t s2=sp.size(); // sigma over R, shift 2
      for(auto&R:grow(k,2)){ P A(R.begin()+1,R.end());A.push_back(R[0]);sp.push_back(A);} size_t s3=sp.size(); // R over R, shift 2
      for(int b=1;b<=k;b++){P A;for(int i=1;i<=k;i++)if(i!=b)A.push_back(i);A.push_back(b);sp.push_back(A);P D_;for(int i=k;i>=1;i--)if(i!=b)D_.push_back(i);D_.push_back(b);sp.push_back(D_);}
      sort(sp.begin(),sp.end());sp.erase(unique(sp.begin(),sp.end()),sp.end()); int bad=0,ex=0; D w=9;P wa; for(auto&A:sp){ if(exceptional(A)){ex++;continue;} Out o=check(A); D z=o.lo/max(o.near_,o.far_); if(z<w){w=z;wa=A;} if(z<=1+1e-9L){bad++; if(bad<4)printf("  undecided k=%d %s lo %.6Lf near %.6Lf (%s) far %.6Lf\n",k,S(A).c_str(),o.lo,o.near_,S(o.w).c_str(),o.far_);} }
      // ordinary A: shift-2 terms absent
      D E3=0;for(int j=3;j<k;j++)E3+=C[2*j][j]*r_[j]; D E2=E3+6*r_[2],e=q/(1-q),dl=e*(1+2*(2*r_[1]+E2)); 
      D g=1e9; for(int m=0;m<2;m++){ if(m==1)continue; D Q=1; D lo=(1-2*E3-dl)/(Q-2*r_[1]+dl); g=min(g,lo/((1+dl)/(Q-r_[1]-2*E3-dl))); g=min(g,lo/((1+dl)/(Q-6*r_[2]-2*E3-dl))); }
      printf("k=%2d shift-2 families %zu %zu %zu, special patterns %zu (exceptional %d), undecided %d, worst ratio %.6Lf at %s | ordinary patterns: guaranteed ratio %.6Lf\n",k,s1,s2-s1,s3-s2,sp.size(),ex,bad,w,S(wa).c_str(),g); fflush(stdout); } }
