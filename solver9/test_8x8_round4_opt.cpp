// Test EXACT closure power of:
//  (1) Smart White #4 (tries up to 12 candidate moves) for PURE STATIC PAIRING!
//  (2) Smart White #3 (tries W5[0..4] order!) at round 3!
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <thread>
#include <unordered_set>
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
bool find_sp(uint64_t fw, uint64_t fb, int node_lim) {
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
bool has_four(uint64_t fw, uint64_t fb, int& blk) {
    uint64_t occ = fw | fb, u = 0;
    for (uint64_t L : ALL_LINES) if (!(L & fw) && __builtin_popcountll(L & fb) >= 4) u |= (L & ~occ);
    if (!u) return false;
    blk = __builtin_ctzll(u);
    return (__builtin_popcountll(u) == 1);
}
int pick_anchor(uint64_t fw, uint64_t fb, const vector<int>& plan) {
    uint64_t occ = fw | fb;
    int blk;
    for (uint64_t L : ALL_LINES) if (!(L & fw) && __builtin_popcountll(L & fb) >= 4) {
        uint64_t e = L & ~occ; if (e) return __builtin_ctzll(e);
    }
    for (int a : plan) if (!((occ >> a) & 1ULL)) return a;
    int bc = -1, bs = -1;
    for (int c = 0; c < CELLS; c++) if (!((occ >> c) & 1ULL)) {
        int s = 0; for (uint64_t L : ALL_LINES) if (!(L & fw) && (L & (1ULL<<c))) s += 1 + 10*__builtin_popcountll(L & fb);
        if (s > bs) { bs = s; bc = c; }
    }
    return bc;
}
uint64_t canon_diag(uint64_t m) {
    uint64_t r = 0; while (m) { int i=__builtin_ctzll(m); m&=m-1; r|=1ULL<<((i%8)*8+(i/8)); } return r;
}
struct PairHash { size_t operator()(const pair<uint64_t,uint64_t>& p) const { uint64_t h=p.first*0x9e3779b97f4a7c15ULL; h^=p.second+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2); return h; } };

int main() {
    init_lines();
    // Use EXACT W5 order: [(3,3), (4,5), (5,4), (1,4), (4,3)]!
    // Wait: test [(3,3), (4,4), (4,5), (5,4), (1,4), (4,3)] vs [(3,3), (4,5), (5,4), (1,4), (4,3)]!
    vector<pair<const char*, vector<int>>> plans = {
        {"W5_EXACT", {3*8+3, 4*8+5, 5*8+4, 1*8+4, 4*8+3, 3*8+4, 4*8+4, 2*8+3, 3*8+2}},
        {"W4_SYM  ", {3*8+3, 4*8+4, 4*8+5, 5*8+4, 1*8+4, 4*8+3, 3*8+2, 2*8+3}},
    };
    for (auto& [nm, pl] : plans) {
        // Expand 1.B(0,0) -> W1 -> B1 -> W2 -> B2 -> W3 -> B3!
        unordered_set<pair<uint64_t,uint64_t>, PairHash> cur;
        cur.insert({0ULL, 1ULL});
        for (int rd = 1; rd <= 3; rd++) {
            unordered_set<pair<uint64_t,uint64_t>, PairHash> nxt;
            for (auto& [fw, fb] : cur) {
                int w = pick_anchor(fw, fb, pl);
                uint64_t fw2 = fw | (1ULL << w);
                uint64_t occ = fw2 | fb;
                for (int b = 0; b < CELLS; b++) if (!((occ >> b) & 1ULL)) {
                    uint64_t fb2 = fb | (1ULL << b);
                    uint64_t dfw = canon_diag(fw2), dfb = canon_diag(fb2);
                    nxt.insert((make_pair(dfw,dfb)<make_pair(fw2,fb2))?make_pair(dfw,dfb):make_pair(fw2,fb2));
                }
            }
            cur = std::move(nxt);
        }
        vector<pair<uint64_t,uint64_t>> vec(cur.begin(), cur.end());
        printf("=== %s: round-3 states = %zu (checking SMART White #4 = up to 64 moves for static pairing!) ===\n", nm, vec.size());
        atomic<size_t> closed{0}, open{0}, idx{0};
        vector<thread> ts;
        for (int t = 0; t < 16; t++) ts.emplace_back([&](){
            while (true) {
                size_t i = idx.fetch_add(1);
                if (i >= vec.size()) break;
                auto [fw, fb] = vec[i];
                uint64_t occ = fw | fb;
                // First try plan move + top 12 scored moves!
                bool ok = false;
                int first = pick_anchor(fw, fb, pl);
                if (find_sp(fw | (1ULL << first), fb, 3000)) ok = true;
                else {
                    // Try top 15 cells by (lines killed + Black threat)
                    pair<int,int> cs[64]; int nc=0;
                    for (int c=0;c<CELLS;c++) if (!((occ>>c)&1ULL)) {
                        int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw)&&(L&(1ULL<<c))) s += 1 + 12*__builtin_popcountll(L&fb);
                        cs[nc++]={s,c};
                    }
                    sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
                    for (int k=0;k<nc && k<15 && !ok;k++) {
                        if (find_sp(fw | (1ULL << cs[k].second), fb, 2500)) ok = true;
                    }
                }
                if (ok) closed++; else open++;
            }
        });
        for (auto& t : ts) t.join();
        printf("  -> SMART White #4: %zu / %zu (%.2f%%) CLOSED AS PURE STATIC PAIRING! (%zu remain!)\n",
               closed.load(), vec.size(), 100.0*closed.load()/vec.size(), open.load());
        fflush(stdout);
    }
    return 0;
}
