// 10-second benchmark: can a FAST partial-pairing -> ResHyper8 (|R|<=14, 0.5ms!)
// REPLACE almost ALL depth>=2 blowups in 8x8 (including 1.B(1,1), 1.B(2,1), AND 1.B(3,1))?!
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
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
        int r4=r+4*dr[d], c4=c+4*dc[d]; if(r4<0||r4>=N||c4<0||c4>=N) continue;
        uint64_t m=0; for(int k=0;k<5;k++) m|=1ULL<<((r+k*dr[d])*N+(c+k*dc[d]));
        ALL_LINES.push_back(m);
    }
}
inline bool has_five(uint64_t m) { for(uint64_t L:ALL_LINES) if((L&m)==L) return true; return false; }

struct MBSolver {
    unordered_map<uint64_t, uint8_t> memo;
    int nodes = 0, limit = 8000;
    bool timed_out = false;
    // Direct bitmask over actual 0..63 indices? Remap R to 0..k-1!
    int R_len;
    bool solve(uint32_t bm, uint32_t mm, bool bturn, const vector<uint32_t>& cur) {
        if (++nodes > limit) { timed_out = true; return false; }
        uint32_t rem[32]; int nr = 0;
        for (uint32_t e : cur) {
            if (e & bm) continue;
            if ((e & ~mm) == 0) return false;
            rem[nr++] = e;
        }
        if (nr == 0) return true;
        uint32_t emp = ((1U << R_len) - 1U) & ~(bm | mm);
        if (!emp) return false;
        uint64_t key = ((uint64_t)bm << 25) | ((uint64_t)mm << 1) | (bturn ? 1ULL : 0ULL);
        auto it = memo.find(key);
        if (it != memo.end()) return it->second != 0;
        if (bturn) {
            uint32_t forced = 0;
            for (int i=0;i<nr;i++) {
                uint32_t av = rem[i] & emp;
                if (!av) { memo[key]=0; return false; }
                if ((av & (av-1)) == 0) forced |= av;
            }
            if (forced) {
                if ((forced & (forced-1)) != 0) { memo[key]=0; return false; }
                vector<uint32_t> nxt(rem, rem+nr);
                bool r = solve(bm | forced, mm, false, nxt);
                if (!timed_out) memo[key] = r ? 1 : 0;
                return r;
            }
            pair<int,uint32_t> cs[24]; int nc=0; uint32_t t=emp;
            while(t){ uint32_t bit=t&-t; t^=bit; int h=0; for(int i=0;i<nr;i++) if(rem[i]&bit) h++; if(h) cs[nc++]={h,bit}; }
            sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
            vector<uint32_t> nxt(rem, rem+nr);
            for(int i=0;i<nc;i++){
                if(solve(bm|cs[i].second, mm, false, nxt)){ memo[key]=1; return true; }
                if(timed_out) return false;
            }
            memo[key]=0; return false;
        } else {
            pair<int,uint32_t> cs[24]; int nc=0; uint32_t pb=0, t=emp;
            while(t){ uint32_t bit=t&-t; t^=bit; int h=0; for(int i=0;i<nr;i++) if(rem[i]&bit) h++; if(h) cs[nc++]={h,bit}; else pb=bit; }
            sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
            if(pb) cs[nc++]={0,pb};
            vector<uint32_t> nxt(rem, rem+nr);
            for(int i=0;i<nc;i++){
                if(!solve(bm, mm|cs[i].second, true, nxt)){ if(!timed_out) memo[key]=0; return false; }
            }
            memo[key]=1; return true;
        }
    }
};

// FAST Residual-Hypergraph test at (fw, fb) (Black to move):
// Greedily build disjoint pairs covering the MOST live lines; any uncovered lines' remaining
// empty cells form R (with |R| <= max_R, |E| <= max_E). Then run MBSolver (bturn=false = Maker moves first!).
bool find_rh(uint64_t fw, uint64_t fb, bool bturn, int max_R, int max_E, int& out_R, int& out_E) {
    if (has_five(fb)) return false;
    uint64_t occ = fw | fb;
    uint64_t need[112]; int nn = 0;
    for (uint64_t L : ALL_LINES) {
        if (L & fw) continue;
        uint64_t out = L & ~occ;
        if (out == 0) return false;
        need[nn++] = out;
    }
    if (nn == 0) { out_R = 0; out_E = 0; return true; }

    // Try greedy pairing stopping when remaining lines fit in max_E & max_R!
    // Score pairs by hits; prioritize covering lines with fewest empty cells FIRST (2, then 3, then 4)!
    uint64_t avail = ~occ;
    uint64_t cov_lo = 0, cov_hi = 0;
    auto is_cov = [&](int i){ return (i<64)?((cov_lo>>i)&1ULL):((cov_hi>>(i-64))&1ULL); };
    auto set_cov = [&](int i){ if(i<64) cov_lo|=1ULL<<i; else cov_hi|=1ULL<<(i-64); };

    // Try 3 random/deterministic strategies: min-slack first, max-hit first, threatening-first!
    for (int strat = 0; strat < 3; strat++) {
        uint64_t av = avail; cov_lo = 0; cov_hi = 0;
        while (true) {
            int rem_cnt = 0; uint64_t rcells = 0;
            int min_sz = 99, min_i = -1;
            int best_h = 0, bu = -1, bv = -1;
            for (int i=0;i<nn;i++) if (!is_cov(i)) {
                uint64_t r = need[i] & av;
                int sz = __builtin_popcountll(r);
                rem_cnt++;
                rcells |= r;
                if (sz < min_sz) { min_sz = sz; min_i = i; }
            }
            if (rem_cnt == 0) { out_R = 0; out_E = 0; return true; }
            int rsz = __builtin_popcountll(rcells);
            if (rem_cnt <= max_E && rsz <= max_R) {
                // Check MBSolver on (rcells, rem edges)!
                int map64[64]; int k = 0; uint64_t t = rcells;
                while (t) { int c = __builtin_ctzll(t); t &= t-1; map64[c] = k++; }
                vector<uint32_t> edges; edges.reserve(rem_cnt);
                bool ok = true;
                for (int i=0;i<nn;i++) if (!is_cov(i)) {
                    uint64_t r = need[i] & av;
                    int sz = __builtin_popcountll(r);
                    if (sz == 0) { ok = false; break; }
                    if (sz == 1 && !bturn) { /* ok if single edge? handled by MB */ }
                    uint32_t e = 0; while (r) { int c = __builtin_ctzll(r); r &= r-1; e |= 1U << map64[c]; }
                    edges.push_back(e);
                }
                if (ok) {
                    MBSolver mb; mb.R_len = k; mb.limit = 15000;
                    if (mb.solve(0, 0, bturn, edges)) {
                        out_R = k; out_E = (int)edges.size();
                        return true;
                    }
                }
            }
            // Pick next pair (u, v) from av!
            if (strat == 0 || strat == 2) {
                // Pick from the tightest uncovered line min_i (or highest Black-count line)!
                int pick_i = min_i;
                if (strat == 2) {
                    int bmax = -1;
                    for (int i=0;i<nn;i++) if (!is_cov(i)) {
                        uint64_t r = need[i] & av;
                        int sz = __builtin_popcountll(r);
                        if (sz < 2) continue;
                        int bc = 5 - __builtin_popcountll(need[i]); // approx black stones on line
                        int sc = bc * 10 - sz;
                        if (sc > bmax) { bmax = sc; pick_i = i; }
                    }
                }
                uint64_t r = need[pick_i] & av;
                if (__builtin_popcountll(r) < 2) break; // can't pair tightest line!
                int cs[5], nc=0; while(r){cs[nc++]=__builtin_ctzll(r); r&=r-1;}
                for (int a=0;a<nc;a++) for (int b=a+1;b<nc;b++) {
                    int h = 0; uint64_t pm = (1ULL<<cs[a])|(1ULL<<cs[b]);
                    for (int i=0;i<nn;i++) if (!is_cov(i) && (need[i]&pm)==pm) h++;
                    if (h > best_h) { best_h = h; bu = cs[a]; bv = cs[b]; }
                }
            } else {
                // Global max-hit pair!
                int cs[64], nc=0; uint64_t t=av; while(t){cs[nc++]=__builtin_ctzll(t);t&=t-1;}
                for (int a=0;a<nc;a++) for (int b=a+1;b<nc;b++) {
                    uint64_t pm = (1ULL<<cs[a])|(1ULL<<cs[b]);
                    int h = 0; for (int i=0;i<nn;i++) if (!is_cov(i) && (need[i]&pm)==pm) h++;
                    if (h > best_h) { best_h = h; bu = cs[a]; bv = cs[b]; }
                }
            }
            if (bu < 0) break;
            uint64_t pm = (1ULL<<bu)|(1ULL<<bv);
            av &= ~pm;
            for (int i=0;i<nn;i++) if (!is_cov(i) && (need[i]&pm)==pm) set_cov(i);
        }
    }
    return false;
}

bool find_w_rh(uint64_t fw, uint64_t fb, int w_lim, int& out_w, int& out_R, int& out_E) {
    if (has_five(fb)) return false;
    uint64_t occ = fw | fb, u4 = 0, u3 = 0;
    for (uint64_t L : ALL_LINES) if (!(L & fw)) {
        int bc = __builtin_popcountll(L & fb);
        if (bc >= 4) u4 |= (L & ~occ);
        else if (bc == 3) u3 |= (L & ~occ);
    }
    if (u4) {
        if (__builtin_popcountll(u4) > 1) return false;
        int blk = __builtin_ctzll(u4);
        if (find_rh(fw | (1ULL << blk), fb, false, 18, 16, out_R, out_E)) { out_w = blk; return true; }
        return false;
    }
    pair<int,int> cs[64]; int nc=0;
    for (int c=0;c<CELLS;c++) if (!((occ>>c)&1ULL)) {
        int s = ((u3>>c)&1ULL) ? 2000 : 0;
        for(uint64_t L:ALL_LINES) if(!(L&fw)&&(L&(1ULL<<c))) { int bc=__builtin_popcountll(L&fb); s += 1 + bc*bc*12; }
        cs[nc++]={s,c};
    }
    sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
    for (int k=0;k<min(nc, w_lim);k++) {
        int w = cs[k].second;
        if (find_rh(fw | (1ULL << w), fb, false, 18, 16, out_R, out_E)) { out_w = w; return true; }
    }
    return false;
}

int main() {
    init_lines();
    auto t0 = chrono::steady_clock::now();
    // Test 1: the two previously catastrophic states from 1.B(1,1) and 1.B(2,2)!
    struct Case { const char* name; uint64_t fw, fb; };
    vector<Case> cases = {
        {"1.B(1,1) state 440 (.B.BB...)", 68853694464ULL, 6656ULL},
        {"1.B(2,2) state 224 (..BBB...)", 68853694464ULL, 1835008ULL},
        {"1.B(2,1) top1 (29013 leaves!)", 34493956096ULL, 26388279197696ULL},
        {"1.B(2,1) top2 (26253 leaves!)", 402653184ULL, 77309542400ULL},
        {"1.B(2,1) top3 (15427 leaves!)", 135266304ULL, 137439608832ULL},
        {"1.B(1,1) state 653 (pass2)",    134219776ULL, 528896ULL},
    };
    for (auto& cs : cases) {
        int w, R, E;
        auto s = chrono::steady_clock::now();
        bool ok = find_w_rh(cs.fw, cs.fb, 20, w, R, E);
        double dt = chrono::duration<double>(chrono::steady_clock::now()-s).count()*1000.0;
        printf("  %-32s -> %s in %.1fms! (w=%d |R|=%d |E|=%d)\n",
               cs.name, ok?"1-LEAF RESHYPER8!!":"miss", dt, w, R, E);
    }

    // Test 2: ALL r2 states of 1.B(1,1) (diag=1, 994 states, NO adaptive w2 needed?!)!
    uint64_t fb0 = 1ULL << (1*8+1), fw1 = 1ULL << (3*8+3);
    struct PH { size_t operator()(const pair<uint64_t,uint64_t>& p) const { return p.first*0x9e3779b97f4a7c15ULL ^ (p.second+0x517cc1b727220a95ULL); } };
    auto canon_d = [](uint64_t m){ uint64_t r=0; while(m){int i=__builtin_ctzll(m);m&=m-1;r|=1ULL<<((i%8)*8+(i/8));} return r; };
    unordered_set<pair<uint64_t,uint64_t>, PH> r2;
    for(int b1=0;b1<64;b1++) if(!((fw1|fb0)&(1ULL<<b1))){
        uint64_t fb1=fb0|(1ULL<<b1);
        int w2=(b1==36||3*8+3==36)?((b1==28||3*8+3==28)?35:28):36;
        uint64_t fw2=fw1|(1ULL<<w2);
        for(int b2=0;b2<64;b2++) if(!((fw2|fb1)&(1ULL<<b2))){
            uint64_t fb2=fb1|(1ULL<<b2);
            if(w2==36){ uint64_t dfw=canon_d(fw2), dfb=canon_d(fb2); r2.insert((make_pair(dfw,dfb)<make_pair(fw2,fb2))?make_pair(dfw,dfb):make_pair(fw2,fb2)); }
            else r2.insert({fw2,fb2});
        }
    }
    vector<pair<uint64_t,uint64_t>> vec(r2.begin(), r2.end());
    atomic<size_t> idx{0}, hit{0}, maxR{0}, maxE{0};
    vector<thread> ts;
    for(int t=0;t<16;t++) ts.emplace_back([&](){
        while(true){
            size_t i=idx.fetch_add(1); if(i>=vec.size()) break;
            int w,R,E; if(find_w_rh(vec[i].first, vec[i].second, 12, w, R, E)){ hit++; if((size_t)R>maxR) maxR=R; if((size_t)E>maxE) maxE=E; }
        }
    });
    for(auto& t:ts) t.join();
    double dt = chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    printf("\n=== 1.B(1,1) ALL %zu r2 STATES: %zu / %zu (%.1f%%!!) CLOSED AS *ONE SINGLE* RESHYPER8 LEAF AT w3 IN %.1fs! (maxR=%zu maxE=%zu) ===\n",
           vec.size(), hit.load(), vec.size(), 100.0*hit.load()/vec.size(), dt, maxR.load(), maxE.load());
    return 0;
}