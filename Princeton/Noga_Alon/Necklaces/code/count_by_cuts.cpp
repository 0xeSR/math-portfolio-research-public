// for given word/values: number of fair splittings and EF1 ones by number of cuts (t=3). reads lines: word v...
#include <cstdio>
#include <iostream>
#include <sstream>
#include <vector>
#include <algorithm>
using namespace std; int n,k,mxc,cw[64],th[8],cur[64]; vector<int> v; long F[40],E[40];
void gen(int i,int cuts,int used,int got[3][8],int*s,int*m){ if(i==n){ if(used<3) return; F[cuts]++; int lo=min(s[0],min(s[1],s[2])); int hi=max(s[0]-m[0],max(s[1]-m[1],s[2]-m[2])); if(hi<=lo) E[cuts]++; return; }
 for(int j=0;j<min(used+1,3);j++){ int nc=cuts+(i&&cur[i-1]!=j); if(nc>mxc||got[j][cw[i]]==th[cw[i]]) continue; got[j][cw[i]]++; cur[i]=j; int om=m[j]; s[j]+=v[i]; m[j]=max(om,v[i]); gen(i+1,nc,max(used,j+1),got,s,m); s[j]-=v[i]; m[j]=om; got[j][cw[i]]--; } }
int main(int c,char**a){ mxc=atoi(a[1]); bool quiet=c>2; string line; long tot=0,bad=0; int worst=0; while(getline(cin,line)){ stringstream ss(line); string w; ss>>w; v.clear(); int x; while(ss>>x) v.push_back(x); n=w.size(); if((int)v.size()!=n) {puts("size?");continue;} k=0; fill(th,th+8,0); for(int i=0;i<n;i++){cw[i]=w[i]-'0';th[cw[i]]++;k=max(k,cw[i]+1);} for(int j=0;j<k;j++) th[j]/=3; fill(F,F+40,0); fill(E,E+40,0); int got[3][8]={{0}},s[3]={0},m[3]={0}; gen(0,0,0,got,s,m); int mn=99; for(int q=39;q>=0;q--) if(E[q]) mn=q; tot++; worst=max(worst,mn); if(!quiet){ printf("%s min cuts for fair EF1: %d |",w.c_str(),mn); for(int q=0;q<=mxc;q++) if(F[q]) printf(" %d:%ld/%ld",q,E[q],F[q]); puts(""); } } printf("instances %ld, largest minimum %d\n",tot,worst); }
