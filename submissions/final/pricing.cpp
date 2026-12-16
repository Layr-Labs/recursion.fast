// Cost distribution of the missing sibling frontier, in bytes.
// Conditional on u distinct positions, their set is uniform. A half-split
// costs a sibling label only if exactly one of its children is empty.
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <vector>
using namespace std;
using Law=vector<pair<int,double>>;
double choose(int n,int k) {
    if(k<0 || k>n)return 0;
    double r=1;
    for(int j=1;j<=k;++j) r*=double(n-j+1)/j;
    return r;
}
int main(int argc,char** argv){
    int t=stoi(argv[1]),row=stoi(argv[2]),h=argc-3;
    if(h>29 || h<1 || t<1 || t>32 || row<0)return 2;
    // For mixed schedules use units of four bits and round once per level.
    int scale = getenv("NIBBLE") ? 2 : 1;
    row *= scale;
    vector<Law> a(t+1);
    a[0]={{0,1}};a[1]={{row,1}};
    for(int l=1;l<=h;++l){
        int m=1<<(l-1),w=stoi(argv[l+2]);
        if (w<1 || w>32*scale) return 2;
        vector<Law> b(t+1);b[0]=a[0];
        for(int u=1;u<=min(t,2*m);++u){
            vector<double> r((row+32*scale*l)*u+1);
            for(int i=max(0,u-m);i<=u/2;++i){
                int j=u-i;
                double p=(i==j?1:2)*choose(m,i)*choose(m,j)/choose(m*2,u);
                for(auto [x,f]:a[i])for(auto [y,g]:a[j])
                    r[x+y+(i==0?w:0)]+=p*f*g;
            }
            for(int x=0;x<(int)r.size();++x) if(r[x]>1e-31)b[u].push_back({x,r[x]});
        }
        a.swap(b);
    }
    vector<double> s(t+1);s[0]=1;
    for(int i=0;i<t;++i)
        for(int u=i+1;u>=0;--u)
            s[u]=s[u]*u/(1<<h)+(u?s[u-1]*(1-double(u-1)/(1<<h)):0);
    vector<double> r((row+32*scale*h)*t+1);
    for(int i=1;i<=t;++i)for(auto [x,f]:a[i])r[(x+scale-1)/scale]+=f*s[i];
    double sum=0;
    for(int x=0;x<(int)r.size();++x)if(r[x]>1e-29){
        sum+=r[x];cout<<x<<" "<<setprecision(16)<<r[x]<<"\n";
    }
    if(abs(sum-1)>1e-10)return 1;
}
