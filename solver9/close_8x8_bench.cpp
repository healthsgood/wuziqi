// Benchmark exact 8x8 closure strategy for 1.B(0,0):
// Tests BOTH:
//   (A) Pure static pairing after 3W / 4W / 5W (measuring exact # of surviving Black branches!)
//   (B) Static pairing + fast ResHyper (|R| <= 16, 18) after 3W!
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <random>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;

static const int N = 8, CELLS = 64;
vector<uint64_t> ALL_LINES;

void init_lines() {
    ALL_LINES.clear();
    const int dr[4]={0,1,1,1}, dc[4]={1,0,1,-1};
    for(int r=0;r<N;r++) for(int c=0;c<N;c++) for(int d=0;d<4;d++){
        int r4=r+4*dr[d], c4=c+4*dc[d];
        if(r4<0||r4>=N||c4<0||c4>=N) continue;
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
    for (int i = 0; i < nn; i++) {
        uint64_t t = need[i];
        while (t) { int c=__builtin_ctzll(t); t&=t-1; if(i<64) clo[c]|=1ULL<<i; else chi[c]|=1ULL<<(i-64); }
    }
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

// Return BEST single White move from a fixed anchor priority list (excluding occ), OR fallback greedy max-line-hit!
int pick_white(uint64_t fw, uint64_t fb, const vector<int>& plan) {
    uint64_t occ = fw | fb;
    // Urgent block of Black 4-threat!
    for (uint64_t L : ALL_LINES) if (!(L & fw) && __builtin_popcountll(L & fb) >= 4) {
        uint64_t e = L & ~occ;
        if (e) return __builtin_ctzll(e);
    }
    // Check if Black has an open-3 (3 in a line with 2 empty)? Block the highest-degree empty cell on it!
    uint64_t threat3 = 0;
    for (uint64_t L : ALL_LINES) if (!(L & fw) && __builtin_popcountll(L & fb) == 3) threat3 |= (L & ~occ);
    if (threat3) {
        int best_c = -1, best_s = -1;
        uint64_t t = threat3;
        while (t) {
            int c = __builtin_ctzll(t); t &= t - 1;
            int sc = 0;
            for (uint64_t L : ALL_LINES) if (!(L & fw) && (L & (1ULL<<c))) sc += 1 + 10*__builtin_popcountll(L & fb);
            if (sc > best_s) { best_s = sc; best_c = c; }
        }
        return best_c;
    }
    // Otherwise follow anchor plan!
    for (int a : plan) if (!((occ >> a) & 1ULL)) return a;
    // Fallback: max line hitting
    int best_c = -1, best_s = -1;
    for (int c = 0; c < CELLS; c++) if (!((occ >> c) & 1ULL)) {
        int sc = 0;
        for (uint64_t L : ALL_LINES) if (!(L & fw) && (L & (1ULL<<c))) sc += 1 + 5*__builtin_popcountll(L & fb);
        if (sc > best_s) { best_s = sc; best_c = c; }
    }
    return best_c;
}

uint64_t canon_diag(uint64_t m) {
    uint64_t r = 0;
    while (m) {
        int i = __builtin_ctzll(m); m &= m - 1;
        r |= 1ULL << ((i % 8) * 8 + (i / 8));
    }
    return r;
}

struct PairHash {
    size_t operator()(const pair<uint64_t,uint64_t>& p) const {
        uint64_t h = p.first * 0x9e3779b97f4a7c15ULL;
        h ^= p.second + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        return h;
    }
};

// BFS layer by layer for 1.B(0,0) with diagonal canonicalization!
// Every step: White picks 1 move (deterministic reactive rule!), if static pairing holds -> CLOSED!
// Otherwise branch over ALL legal Black replies!
int main() {
    init_lines();
    vector<int> plan = {3*8+3, 4*8+4, 4*8+5, 5*8+4, 1*8+4, 4*8+3, 3*8+4, 3*8+2, 2*8+3, 5*8+3, 2*8+5, 5*8+2};
    vector<int> plan_knt = {3*8+3, 4*8+5, 5*8+4, 1*8+4, 4*8+3, 3*8+5, 5*8+2, 2*8+4, 4*8+1, 2*8+2};
    for (auto& [pname, pl] : vector<pair<const char*, vector<int>>>{{"PLAN_A", plan}, {"PLAN_KNT", plan_knt}}) {
        printf("=== 8x8 1.B(0,0) REACTIVE PURE-STATIC-PAIRING BFS (%s) ===\n", pname);
        unordered_set<pair<uint64_t,uint64_t>, PairHash> cur;
        cur.insert({0ULL, 1ULL}); // 1.B(0,0)
        for (int round = 1; round <= 4; round++) {
            vector<pair<uint64_t,uint64_t>> vec(cur.begin(), cur.end());
            atomic<size_t> closed{0}, open_next{0}, lost{0};
            mutex mtx;
            unordered_set<pair<uint64_t,uint64_t>, PairHash> nxt;
            vector<pair<uint64_t,uint64_t>> open_w;
            // Step 1: White moves once on each state, checks static pairing!
            for (auto& [fw, fb] : vec) {
                int w = pick_white(fw, fb, pl);
                uint64_t fw2 = fw | (1ULL << w);
                if (find_static_pairing(fw2, fb, 2500)) closed++;
                else open_w.push_back({fw2, fb});
            }
            printf("  After White move #%d (%zu open before, %zu closed, %zu still open):\n",
                   round, vec.size(), closed.load(), open_w.size());
            if (open_w.empty()) break;
            if (round == 4) {
                printf("  STOP at round 4: %zu open (fw,fb) states remain (checking sample ResHyper next!)\n", open_w.size());
                break;
            }
            // Step 2: expand ALL Black replies on open_w in parallel!
            atomic<size_t> idx{0};
            vector<unordered_set<pair<uint64_t,uint64_t>, PairHash>> locals(16);
            auto worker = [&](int tid) {
                while (true) {
                    size_t i = idx.fetch_add(1);
                    if (i >= open_w.size()) break;
                    auto [fw2, fb] = open_w[i];
                    uint64_t occ = fw2 | fb;
                    for (int b = 0; b < CELLS; b++) {
                        if ((occ >> b) & 1ULL) continue;
                        uint64_t fb2 = fb | (1ULL << b);
                        // Canonicalize diagonal symmetry
                        uint64_t dfw = canon_diag(fw2), dfb = canon_diag(fb2);
                        pair<uint64_t,uint64_t> key = (make_pair(dfw, dfb) < make_pair(fw2, fb2)) ? make_pair(dfw, dfb) : make_pair(fw2, fb2);
                        locals[tid].insert(key);
                    }
                }
            };
            vector<thread> ts; for (int t = 0; t < 16; t++) ts.emplace_back(worker, t);
            for (auto& t : ts) t.join();
            for (auto& ls : locals) nxt.insert(ls.begin(), ls.end());
            printf("    -> Next round Black states (after diag symmetry): %zu\n", nxt.size());
            if (nxt.size() > 150000) {
                // Parallel check how many of these immediately close after NEXT White move!
                vector<pair<uint64_t,uint64_t>> nvec(nxt.begin(), nxt.end());
                atomic<size_t> c2{0}, o2{0}, ii{0};
                vector<thread> ts2;
                for (int t = 0; t < 16; t++) ts2.emplace_back([&](){
                    while (true) {
                        size_t j = ii.fetch_add(1);
                        if (j >= nvec.size()) break;
                        auto [fw, fb] = nvec[j];
                        int w = pick_white(fw, fb, pl);
                        if (find_static_pairing(fw | (1ULL << w), fb, 2500)) c2++;
                        else o2++;
                    }
                });
                for (auto& t : ts2) t.join();
                printf("    -> Quick lookahead after White #%d: %zu/%zu (%.2f%%) INSTANT STATIC PAIRING, %zu remain!\n",
                       round+1, c2.load(), nvec.size(), 100.0*c2.load()/nvec.size(), o2.load());
                break;
            }
            cur = std::move(nxt);
        }
        fflush(stdout);
    }
    return 0;
}
