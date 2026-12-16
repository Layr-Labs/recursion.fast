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
int main(){
 int id,n;unsigned seed;
 while(scanf("%d%d%u",&id,&n,&seed)==3){
  Level l[3];for(int i=0;i<3;i++)l[i].init(i);
  int cutoff0,cutoff1,cap0,cap1,cap2,goal;
  scanf("%d%d%d%d%d%d",&cutoff0,&cutoff1,&cap0,&cap1,&cap2,&goal);
  int caps[]={cap0,cap1,cap2},targets[]={cutoff0,cutoff1,goal};
  mt19937_64 rng(seed);double sum=0,sw=0;
  vector<int> lengths;vector<double> work;
  int small=0,fit[3]={},both[3]={},beat=0,packed=0,joint=0,large=0;
  for(int i=0;i<n;i++){
   double used=0;int len=(id<=11?11740:11735);
   for(int j=0;j<3;j++){
    int best=99999; double start=used;
    do {
     double delay=1e-6*(1+geometric_distribution<unsigned long long>(1e-6/l[j].M)(rng));
     if(best!=99999 && used+delay>caps[j]){used=caps[j];break;}
     used+=delay;
     best=min(best,l[j].sample(rng));
    }while(used<caps[j] && len+best>targets[j]);
    if(used-start>4294.967296)large++; len+=best;
   }
   packed+=len<50084;joint+=used<=125 && len<50084; lengths.push_back(len);work.push_back(used);small+=len<50000;beat+=len<50918;
   for(int k=0;k<3;k++)if(used<=100+25*k){fit[k]++;both[k]+=len<50000;}
   sw+=used;sum+=len;
  }
  sort(lengths.begin(),lengths.end());sort(work.begin(),work.end());
  printf("%d %.2f %d %d %d %.4f %.4f %.2f %.2f",id,sum/n,lengths[n/10],lengths[n/2],lengths[n*9/10],small/double(n),beat/double(n),sw/n,work[n*95/100]);
  for(int k=0;k<3;k++)printf(" %.4f %.4f",fit[k]/double(n),both[k]/double(n));
  printf(" %.4f %.4f %.2f %d\n",packed/double(n),joint/double(n),work[n*99/100],large);fflush(stdout);
 }
}
