#include "level.hpp"
#include <fstream>
struct Stats{
 vector<int> len;vector<double> work;
 double sw=0,sl=0;int hit=0,joint=0;
 void add(int l,double w){sw+=w;sl+=l;hit+=l<50000;joint+=l<50000&&w<=123;len.push_back(l);work.push_back(w);}
 void report(const char* name){
  int n=len.size();sort(len.begin(),len.end());sort(work.begin(),work.end());
  printf("%-14s %9.2f %6d %6d %7.3f %7.3f %8.2f %8.2f %8.2f\n",name,sl/n,len[n/2],len[n*95/100],100.*hit/n,100.*joint/n,sw/n,work[n*95/100],work[n*99/100]);
 }
};
int main(int argc,char**argv){
 int id,n;unsigned seed;if(scanf("%d%d%u",&id,&n,&seed)!=3)return 1;
 Level l[3];for(int i=0;i<3;i++)l[i].init(i);
 int base[3],limit[3];scanf("%d%d%d%d%d%d",base,base+1,limit,limit+1,limit+2,base+2);
 if(id!=22)return 3; if(argc>1)seed=atoi(argv[1]);
 if(argc>2)n=atoi(argv[2]);
 ifstream f("fast.txt");int first,cut[38265];f>>first;for(int &v:cut)f>>v;if(!f)return 2;
 int budgets[][3]={{36,82,123},{36,82,123},{36,82,123},{45,100,123},{50,105,123},{60,110,123},{123,123,123},{1<<28,1<<28,1<<28}};
 const char* names[]={"Focus","middle only","DP 36/82","DP 45/100","DP 50/105","DP 60/110","DP 123/123","DP unlimited"};
 constexpr int K=sizeof(budgets)/sizeof(budgets[0]);Stats stats[K];
 mt19937_64 rng(seed);
 for(int i=0;i<n;i++){
  double used[K]={};int len[K];fill(len,len+K,11735);
  for(int j=0;j<3;j++){
   vector<pair<double,int>> stream;
   for(int m=0;m<K;m++){
    int goal=base[j]-len[m];
    if(m>=2&&j==0)goal=first;
    if(m>=1&&j==1)goal=cut[49999-len[m]];
    int best=99999;
    // All policies see the same sequence at each level. First passing draw is mandatory.
    for(int k=0;;k++){
     if(k==stream.size()){
      double dt=1e-6*(1+geometric_distribution<unsigned long long>(1e-6/l[j].M)(rng));
      stream.emplace_back(dt,l[j].sample(rng));
     }
     double cap=budgets[m][j],dt=stream[k].first;
     if(k&&used[m]+dt>cap){used[m]=cap;break;}
     used[m]+=dt;best=min(best,stream[k].second);
     if(best<=goal||used[m]>=cap)break;
    }
    len[m]+=best;
   }
  }
  for(int m=0;m<K;m++)stats[m].add(len[m],used[m]);
 }
 printf("seed %u, n %d. joint = <50000 and <=123M\npolicy              mean    med    p95    hit%%  joint%%    meanM     p95M     p99M\n",seed,n);
 for(int m=0;m<K;m++)stats[m].report(names[m]);
}
