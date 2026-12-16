#include <cstdio>
#include <algorithm>
#include <random>
#include <vector>
#include <array>
#include <cmath>
using namespace std;
struct Level {
 int h,q,row,w[30]{},s[30]{};
 double M;
 void init(int i){
  h=26-i;row=8*(i==2?240:256);
  scanf("%d%lf",&q,&M);
  for(int d=0;d<h;d++)scanf("%d",&w[d]);
  for(int k=h-1;k>=0;k--)s[k]=s[k+1]+w[k];
 }
 int sample(mt19937_64 &rng){
  unsigned a[24];
  for(int i=0;i<q;i++)a[i]=rng()>>(64-h);
  sort(a,a+q);int cost=s[0]+row*q;
  for(int i=1;i<q;i++){
   if(a[i]==a[i-1]){if(h==24)cost-=row;continue;}
   int l=__builtin_clz(a[i]^a[i-1])-(32-h);
   cost+=s[l+1]-w[l];
  }
  return (cost+7)/8;
 }
};
