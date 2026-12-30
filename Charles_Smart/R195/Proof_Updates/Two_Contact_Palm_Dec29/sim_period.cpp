#include <iostream>
#include <vector>
#include <random>
#include <algorithm>
#include <cmath>
#include <iomanip>
struct Pt{double x,y;};
int main(int argc,char**argv){
 const double L=std::stod(argv[1]); long N=std::stol(argv[2]); unsigned seed=std::stoul(argv[3]);
 std::mt19937_64 rng(seed); std::uniform_real_distribution<double> U(0,1); std::exponential_distribution<double>E(L);
 std::vector<Pt> old{{0,0},{L,L*L/2}};
 auto value=[&](double x){auto i=std::upper_bound(old.begin(),old.end(),x,[](double a,Pt b){return a<b.x;})-old.begin();if(i==0)i=1;if(i==old.size())i=old.size()-1;auto a=old[i-1];auto b=old[i];return a.y+(b.y-a.y)*(x-a.x)/(b.x-a.x);};
 double acc=0,sum=0,sum2=0;long batches=0; const long burn=2000,batch=2000;
 for(long it=0;it<N+burn;it++){
  double rmin=1e100;for(auto p:old)rmin=std::min(rmin,p.y-p.x*p.x/2);
  double z=E(rng),x0=L*U(rng),y0=value(x0)+z, maxres=y0-x0*x0/2+L*L/8;
  double H=std::max(0.,maxres-rmin-z);
  long K=std::poisson_distribution<long>(L*H)(rng);
  std::vector<Pt> pts{{x0,y0}};
  for(long i=0;i<K;i++){double x=L*U(rng);double y=value(x)+z+H*U(rng);if(y-x*x/2<=maxres)pts.push_back({x,y});}
  std::sort(pts.begin(),pts.end(),[](Pt a,Pt b){return a.x<b.x;});
  std::vector<Pt> hull;
  for(int k=-2;k<=2;k++) for(auto p:pts){double x=p.x+k*L,y=p.y+k*L*p.x+k*k*L*L/2;while(hull.size()>=2){auto a=hull[hull.size()-2],b=hull.back();if((b.x-a.x)*(y-b.y)-(b.y-a.y)*(x-b.x)>0)break;hull.pop_back();}hull.push_back({x,y});}
  std::vector<Pt> neu;
  for(size_t i=1;i<hull.size();i++){auto a=hull[i-1],b=hull[i];if(a.x<0&&b.x>=0)neu.push_back({0,a.y+(b.y-a.y)*(0-a.x)/(b.x-a.x)});if(b.x>0&&b.x<L)neu.push_back(b);if(a.x<L&&b.x>=L){neu.push_back({L,a.y+(b.y-a.y)*(L-a.x)/(b.x-a.x)});break;}}
  double mean=0;for(size_t i=1;i<neu.size();i++)mean+=(neu[i].x-neu[i-1].x)*(neu[i].y+neu[i-1].y)/2/L;mean-=L*L/6;
  for(auto &p:neu)p.y-=mean;
  old=std::move(neu);
  if(it>=burn){acc+=mean;if((it-burn+1)%batch==0){double m=acc/batch;sum+=m;sum2+=m*m;batches++;acc=0;}}
 }
 double mean=sum/batches, se=std::sqrt((sum2/batches-mean*mean)/(batches-1));std::cout<<L<<" "<<batches*batch<<" "<<std::setprecision(12)<<mean<<" "<<se<<"\n";
}
