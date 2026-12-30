// SB(3,n), n odd: pair the nonzero ternary necklaces by changing one letter 1<->2, bump exactly at the lines used, and check that the walk is one cycle of length 3^n.
// mode m: perfect matching found by Hopcroft-Karp style augmentation (all odd n);  mode p: explicit rule for prime n.
#include <cstdio>
#include <vector>
#include <cstdlib>
#include <algorithm>
#include <cstring>
using namespace std; typedef long long ll;
int main(int c,char**v){ int n=atoi(v[1]); bool prime=v[2][0]=='p'; ll V=1;for(int i=0;i<n;i++)V*=3; ll W=V/3; vector<char> T(W,0);
 auto rot=[&](ll x){return (x%W)*3+x/W;};
 if(prime){ int full=(1<<n)-1; for(ll t=0;t<W;t++){ ll z=t; bool zero=false; int u=1; ll s=0; for(int i=n-1;i>=1;i--){int d=z%3;z/=3; if(d==0)zero=true; else u|=1<<(n-1-i); if(d==2)s+=i;} // position i of t, 1..n-1
     if(!zero){T[t]=s%n==0;continue;} int w=0; { // support word read from the front: position 0 is the varied (nonzero) letter
       ll y=t; vector<int> a(n); a[0]=1; for(int i=n-1;i>=1;i--){a[i]=(y%3)!=0;y/=3;} for(int i=0;i<n;i++)w=2*w+a[i]; }
     bool best=true; int r=w; for(int k=1;k<n;k++){ r=((r<<1)&full)|(r>>(n-1)); if(r>w){best=false;break;} } T[t]=best; } }
 else { vector<int> id(V,-1); vector<ll> rep; for(ll x=0;x<V;x++)if(id[x]<0){ ll y=x; do{id[y]=rep.size();y=rot(y);}while(y!=x); rep.push_back(x);} int N=rep.size();
   vector<char> side(N); for(int i=0;i<N;i++){int k=0;for(ll z=rep[i];z;z/=3)k+=z%3==2;side[i]=k&1;}
   vector<int> mate(N,-1); vector<ll> via(N,-1); auto nb=[&](int a,auto f){ ll y=rep[a]; do{ int d=y/W; if(d){ ll t=y%W; int b=id[(3-d)*W+t]; if(f(b,t))return true; } y=rot(y);}while(y!=rep[a]); return false; };
   vector<int> dist(N); int matched=0; while(true){ vector<int> q; fill(dist.begin(),dist.end(),-1); for(int a=1;a<N;a++)if(!side[a]&&mate[a]<0){dist[a]=0;q.push_back(a);} bool found=false; for(size_t h=0;h<q.size();h++){int a=q[h]; nb(a,[&](int b,ll){ if(mate[b]<0)found=true; else if(dist[mate[b]]<0){dist[mate[b]]=dist[a]+1;q.push_back(mate[b]);} return false;}); } if(!found)break;
     struct F{ static bool go(int a,decltype(nb)&nb,vector<int>&mate,vector<int>&dist,vector<ll>&via){ int da=dist[a]; dist[a]=-2; return nb(a,[&](int b,ll t){ if(mate[b]<0||(dist[mate[b]]==da+1&&go(mate[b],nb,mate,dist,via))){mate[b]=a;mate[a]=b;via[a]=via[b]=t;return true;} return false;}); } };
     int g=0; for(int a=1;a<N;a++)if(!side[a]&&mate[a]<0&&dist[a]==0)g+=F::go(a,nb,mate,dist,via); if(!g)break; matched+=g; }
   int un=0; for(int a=0;a<N;a++){ if(mate[a]>=0)T[via[a]]=1; else if(rep[a]!=0)un++; } printf("n=%d necklaces %d unmatched nonzero %d; ",n,N,un); }
 ll x=0,l=0,cnt=0; do{ ll t=x%W; int a=x/W; if(T[t]&&++a==3)a=0; x=t*3+a; l++; }while(x&&l<=V); for(char g:T)cnt+=g; printf("n=%d %s: bump set %lld, walk from 0 closes after %lld steps, 3^n = %lld %s\n",n,prime?"explicit rule":"matching",cnt,l,V,l==V?"HAMILTONIAN":"no"); }
