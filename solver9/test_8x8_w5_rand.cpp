
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <random>
#include <vector>
using namespace std;
static const int N = 8, CELLS = 64;
vector<uint64_t> ALL_LINES;
void init_lines() {
    const int dr[4]={0,1,1,1}, dc[4]={1,0,1,-1};
    for(int r=0;r<N;r++) for(int c=0;c<N;c++) for(int d=0;d<4;d++){
        int r4=r+4*dr[d], c4=c+4*dc[d]; if(r4<0||r4>=N||c4<0||c4>=N) continue;
        uint64_t m=0; for(int k=0;k<5;k++) m|=1ULL<<((r+k*dr[d])*N+(c+k*dc[d]));
        ALL_LINES.push_back(m);
    }
}
bool find_static_pairing(uint64_t fw, uint64_t fb, int node_lim) {
    uint64_t need[112]; int nn = 0; uint64_t occ = fw | fb;
    for (uint64_t m : ALL_LINES) {
        if (m & fw) continue;
        uint64_t out = m & ~occ;
        if (__builtin_popcountll(out) < 2) return false;
        need[nn++] = out;
    }
    if (nn == 0) return true;
    uint64_t clo[64]={0}, chi[64]={0};
    for (int i = 0; i < nn; i++) { uint64_t t=need[i]; while(t){int c=__builtin_ctzll(t);t&=t-1; if(i<64) clo[c]|=1ULL<<i; else chi[c]|=1ULL<<(i-64);} }
    uint64_t alo=(nn>=64)?~0ULL:((1ULL<<nn)-1ULL), ahi=(nn<=64)?0ULL:((1ULL<<(nn-64))-1ULL);
    uint64_t avail = ~occ; int nodes = 0;
    auto dfs=[&](auto& self, uint64_t ulo, uint64_t uhi, uint64_t av)->bool{
        if((ulo|uhi)==0) return true;
        if(++nodes>node_lim) return false;
        int bn=100; uint64_t bm=0, t=ulo;
        while(t){int i=__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;}}
        if(bn>2){t=uhi;while(t){int i=64+__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;}}}
        int ac[5],na=0;while(bm){ac[na++]=__builtin_ctzll(bm);bm&=bm-1;}
        struct Opt{int u,v;uint64_t hl,hh;int cnt;} o[10]; int no=0;
        for(int i=0;i<na;i++)for(int j=i+1;j<na;j++){uint64_t hl=clo[ac[i]]&clo[ac[j]]&ulo,hh=chi[ac[i]]&chi[ac[j]]&uhi;o[no++]={ac[i],ac[j],hl,hh,__builtin_popcountll(hl)+__builtin_popcountll(hh)};}
        sort(o,o+no,[](auto&a,auto&b){return a.cnt>b.cnt;});
        for(int k=0;k<no;k++){uint64_t bit=(1ULL<<o[k].u)|(1ULL<<o[k].v);if(self(self,ulo&~o[k].hl,uhi&~o[k].hh,av&~bit))return true;if(nodes>node_lim)return false;}
        return false;
    };
    return dfs(dfs,alo,ahi,avail);
}
int main() {
    init_lines();
    uint64_t W5 = (1ULL<<(3*8+3))|(1ULL<<(4*8+5))|(1ULL<<(5*8+4))|(1ULL<<(1*8+4))|(1ULL<<(4*8+3));
    uint64_t W6 = W5 | (1ULL<<(2*8+2));
    uint64_t W4 = (1ULL<<(3*8+3))|(1ULL<<(4*8+5))|(1ULL<<(5*8+4))|(1ULL<<(1*8+4));
    // First sample random 3, 4 extra Black stones (not hitting W) — plus check if Black even has a 3-in-a-row threat!
    mt19937_64 rng(42);
    for (auto [name, W] : vector<pair<const char*,uint64_t>>{{"W5",W5},{"W6",W6}}) {
        vector<int> pool; for(int i=1;i<CELLS;i++) if(!((W>>i)&1ULL)) pool.push_back(i);
        for (int kb : {3, 4, 5}) {
            int ok=0, tot=5000, fix1=0;
            for (int t = 0; t < tot; t++) {
                uint64_t fb = 1ULL;
                for (int j = 0; j < kb; j++) {
                    int idx = rng() % pool.size();
                    while ((fb >> pool[idx]) & 1ULL) idx = (idx + 1) % pool.size();
                    fb |= 1ULL << pool[idx];
                }
                if (find_static_pairing(W, fb, 3000)) ok++;
            }
            printf("8x8 1.B(0,0) + %s + %d random B stones: %d/%d (%.2f%%) static pairing!\n", name, kb, ok, tot, 100.0*ok/tot);
        }
    }
    return 0;
}
