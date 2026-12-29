// FIX the `White #3` anchor bug!
// At round 3 (only 994 states after 2.W(3,3), 4.W(4,4)!), instead of blindly playing
// (4,5) -> (5,4) -> (1,4), pick the White #3 that closes the MOST Black replies via
// PURE STATIC PAIRING at White #4 (checking ALL 64 moves for White #4)!
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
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
// Returns true iff ALL legal Black replies b after (fw3, fb) can be closed by some White #4 static pairing!
bool check_w3_all_b(uint64_t fw3, uint64_t fb, int& out_fails) {
    uint64_t occ = fw3 | fb;
    out_fails = 0;
    for (int b = 0; b < CELLS; b++) if (!((occ >> b) & 1ULL)) {
        uint64_t fb3 = fb | (1ULL << b), occ3 = fw3 | fb3;
        bool ok = false;
        // Try urgent block first!
        for (uint64_t L : ALL_LINES) if (!(L & fw3) && __builtin_popcountll(L & fb3) >= 4) {
            uint64_t e = L & ~occ3;
            if (e && find_sp(fw3 | (1ULL << __builtin_ctzll(e)), fb3, 6000)) { ok = true; }
            break;
        }
        if (!ok) {
            pair<int,int> cs[64]; int nc=0;
            for (int c=0;c<CELLS;c++) if (!((occ3>>c)&1ULL)) {
                int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw3)&&(L&(1ULL<<c))) s += 1 + 12*__builtin_popcountll(L&fb3);
                cs[nc++]={s,c};
            }
            sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
            for (int k=0;k<nc && !ok;k++) {
                if (find_sp(fw3 | (1ULL << cs[k].second), fb3, 5000)) ok = true;
            }
        }
        if (!ok) out_fails++;
    }
    return out_fails == 0;
}
uint64_t canon_diag(uint64_t m) { uint64_t r=0; while(m){int i=__builtin_ctzll(m);m&=m-1;r|=1ULL<<((i%8)*8+(i/8));} return r; }
struct PairHash { size_t operator()(const pair<uint64_t,uint64_t>& p) const { uint64_t h=p.first*0x9e3779b97f4a7c15ULL; h^=p.second+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2); return h; } };

int main() {
    init_lines();
    // Generate ALL 994 canonical round-2 states after 1.B(0,0), 2.W(3,3), 3.B(b1), 4.W(4,4), 5.B(b2)!
    unordered_set<pair<uint64_t,uint64_t>, PairHash> r2;
    uint64_t fw1 = 1ULL << (3*8+3), fb0 = 1ULL;
    for (int b1 = 0; b1 < CELLS; b1++) {
        if ((fw1 | fb0) & (1ULL << b1)) continue;
        uint64_t fb1 = fb0 | (1ULL << b1);
        uint64_t w2 = (b1 == 4*8+4) ? (3*8+4) : (4*8+4);
        uint64_t fw2 = fw1 | (1ULL << w2);
        for (int b2 = 0; b2 < CELLS; b2++) {
            if ((fw2 | fb1) & (1ULL << b2)) continue;
            uint64_t fb2 = fb1 | (1ULL << b2);
            uint64_t dfw = canon_diag(fw2), dfb = canon_diag(fb2);
            r2.insert((make_pair(dfw,dfb)<make_pair(fw2,fb2))?make_pair(dfw,dfb):make_pair(fw2,fb2));
        }
    }
    vector<pair<uint64_t,uint64_t>> vec(r2.begin(), r2.end());
    printf("Testing ALL %zu round-2 states of 8x8 1.B(0,0) for 100%% PURE STATIC PAIRING AT WHITE #4!!\n", vec.size());
    fflush(stdout);

    atomic<size_t> closed{0}, open{0}, tot_fails{0}, idx{0};
    vector<int> fails_per(vec.size(), 99);
    // Candidate White #3 moves tried FIRST (in priority order)!
    const int PREF[] = {4*8+5, 5*8+4, 3*8+4, 4*8+3, 2*8+5, 5*8+2, 3*8+5, 5*8+3, 2*8+4, 4*8+2, 1*8+4, 4*8+1, 2*8+3, 3*8+2, 4*8+6, 6*8+4, 3*8+6, 6*8+3};
    vector<thread> ts;
    for (int t = 0; t < 16; t++) ts.emplace_back([&](){
        while (true) {
            size_t i = idx.fetch_add(1);
            if (i >= vec.size()) break;
            auto [fw2, fb2] = vec[i];
            uint64_t occ = fw2 | fb2;
            int best_f = 999;
            // First try preferred anchors, stop immediately on 0 fails!
            for (int w3 : PREF) {
                if ((occ >> w3) & 1ULL) continue;
                int nf = 0;
                if (check_w3_all_b(fw2 | (1ULL << w3), fb2, nf)) { best_f = 0; break; }
                if (nf < best_f) best_f = nf;
                // Early optimization: only try all if needed
            }
            if (best_f > 0) {
                // Try ALL remaining empty cells!
                for (int w3 = 0; w3 < CELLS && best_f > 0; w3++) {
                    if ((occ >> w3) & 1ULL) continue;
                    bool seen = false; for (int p : PREF) if (p == w3) seen = true; if (seen) continue;
                    int nf = 0;
                    if (check_w3_all_b(fw2 | (1ULL << w3), fb2, nf)) { best_f = 0; break; }
                    if (nf < best_f) best_f = nf;
                }
            }
            fails_per[i] = best_f;
            if (best_f == 0) closed++;
            else { open++; tot_fails += best_f; }
        }
    });
    for (auto& t : ts) t.join();
    printf("RESULT: %zu / %zu (%.2f%%!!) ROUND-2 STATES CLOSED 100.0%% AS PURE STATIC PAIRING AT WHITE #4!!\n",
           closed.load(), vec.size(), 100.0*closed.load()/vec.size());
    printf("  Only %zu open round-2 states, total %zu failing round-3 Black replies across ENTIRE 8x8 (0,0)!!\n",
           open.load(), tot_fails.load());
    int shown = 0;
    for (size_t i = 0; i < vec.size() && shown < 10; i++) if (fails_per[i] > 0) {
        shown++; auto [fw, fb] = vec[i];
        printf("  OPEN #%d (best_fails=%d): W=[", shown, fails_per[i]);
        for(int c=0;c<64;c++) if((fw>>c)&1ULL) printf("(%d,%d),",c/8,c%8);
        printf("] B=["); for(int c=0;c<64;c++) if((fb>>c)&1ULL) printf("(%d,%d),",c/8,c%8);
        printf("]\n");
    }
    return 0;
}
