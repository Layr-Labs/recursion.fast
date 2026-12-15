// Merkle multiproof size for uniform positions sampled with replacement.
// Condition on the distinct leaves, then split the occupied trie hypergeometrically.
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using Distribution = std::vector<long double>;
long double choose(int n, int k) {
    if (k < 0 || k > n) return 0;
    long double product = 1;
    for (int i = 1; i <= k; ++i) product *= (n - i + 1) / static_cast<long double>(i);
    return product;
}
int main(int argc, char** argv) {
    if (argc != 5) return 2;
    int height = std::stoi(argv[1]), queries = std::stoi(argv[2]), width = std::stoi(argv[3]);
    if (height < 1 || height > 30 || queries < 1 || queries > 64 || width < 1) return 2;
    int leaves = 1 << height;
    std::vector<Distribution> last(queries + 1);
    last[0] = {1}; last[1] = {1};
    for (int h = 1; h <= height; ++h) {
        int half = 1 << (h-1);
        std::vector<Distribution> now(queries + 1);
        now[0] = {1};
        for (int u = 1; u <= std::min(queries, 2 * half); ++u) {
            auto& total = now[u];
            total.resize(h*u + 1);
            long double denominator = choose(2*half,u);
            for (int a = std::max(0, u-half); a <= u/2; ++a) {
                int b=u-a, sibling=(a==0);
                long double weight=choose(half,a)*choose(half,b)/denominator*(a==b ? 1 : 2);
                const auto& left=last[a]; const auto& right=last[b];
                for (size_t i=0;i<left.size();++i) {
                    if (left[i]==0) continue;
                    for (size_t j=0;j<right.size();++j)
                        total[i+j+sibling]+=weight*left[i]*right[j];
                }
            }
            while (!total.empty() && total.back()==0) total.pop_back();
        }
        last.swap(now);
    }
    Distribution occupancy(queries+1); occupancy[0]=1;
    for(int k=0;k<queries;++k) {
        Distribution next(queries+1);
        for(int u=0;u<=k && u<=leaves;++u) {
            next[u]+=occupancy[u]*u/leaves;
            next[u+1]+=occupancy[u]*(leaves-u)/leaves;
        }
        occupancy.swap(next);
    }
    std::map<int,long double> costs;
    for(int u=1;u<=std::min(queries,leaves);++u)
        for(size_t s=0;s<last[u].size();++s)
            if(last[u][s]) costs[width*u+(std::stoi(argv[4])*s+7)/8]+=occupancy[u]*last[u][s];
    long double sum=0;
    for(auto [bytes,probability]:costs) {
        sum+=probability;
        std::cout<<bytes<<' '<<std::setprecision(20)<<probability<<'\n';
    }
    if(std::abs(sum-1.L)>1e-13L) throw std::runtime_error("opening law lost probability");
}
