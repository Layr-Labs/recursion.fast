// Independent sampler using a level-by-level walk of each opening frontier.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <vector>
int main() {
    std::mt19937_64 generator(0x06250371);
    const int heights[] = {23,23,21}, counts[] = {35,22,17}, widths[] = {228,256,496};
    for (int level=0;level<3;++level) {
        const int height=heights[level], count=counts[level], mask=(1<<height)-1;
        std::map<int,int> histogram;
        for (int n=0;n<600000;++n) {
            std::vector<int> nodes(count);
            for (int j=0;j<count;++j) nodes[j]=generator()&mask;
            std::sort(nodes.begin(),nodes.begin()+count);
            int k=std::unique(nodes.begin(),nodes.begin()+count)-nodes.begin();
            int row_bytes=k*widths[level], siblings=0;
            for (int j=0;j<height;++j) {
                for (int u=0;u<k;++u) nodes[u]>>=1;
                int parents=std::unique(nodes.begin(),nodes.begin()+k)-nodes.begin();
                siblings+=2*parents-k;k=parents;
            }
            ++histogram[row_bytes+(228*siblings+7)/8];
        }
        for(auto [bytes,frequency]:histogram) std::cout<<level<<' '<<bytes<<' '<<frequency<<'\n';
    }
}
