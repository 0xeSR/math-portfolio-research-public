#include <random>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <string>
int main(int c,char**v){ std::string A=v[1],B=v[2]; long M=atol(v[3]); int k=A.size(); std::mt19937_64 g(atoi(v[4])); std::vector<int> ia(k),ib(k); for(int i=0;i<k;i++){ia[A[i]-'1']=i;ib[B[i]-'1']=i;} long b=0; std::vector<unsigned long long> w(1<<16);
 for(long t=0;t<M;t++){ int n=0; auto at=[&](int i)->unsigned long long&{return w[i&65535];}; for(;;){ at(n++)=g(); if(n<k)continue; int s=n-k; bool a=true,q=true; for(int i=0;i+1<k&&(a||q);i++){a=a&&at(s+ia[i])<at(s+ia[i+1]);q=q&&at(s+ib[i])<at(s+ib[i+1]);} if(a)break; if(q){b++;break;} } }
 double p=double(b)/M; printf("%s vs %s: odds of reply %.5f +- %.5f\n",v[1],v[2],p/(1-p),sqrt(p*(1-p)/M)/((1-p)*(1-p))); }
