// Test: how many of the 81.6% bottleneck `depth>=1` C-nodes in sc8_11.txt close as
// 1 SINGLE ResHyper8 leaf (|R|<=14, |E|<=12) using a REAL backtracking partial-pairer + SA?!
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
using namespace std;

atomic<int> h_sz{0}, h_op{0}, h_mb{0}, h_live_ok{0}, h_tot_try{0};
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
    int R_len;
    unordered_map<uint64_t, uint8_t> memo;
    int nodes = 0, limit = 15000;
    bool timed_out = false;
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

// Backtracking outer-pairer that covers ALL live lines NOT touching R_mask (with |w ∩ R| < t_thresh)!
bool find_outer_pairing(const vector<uint64_t>& live, uint64_t occ, uint64_t R_mask, int t_thresh, int node_lim) {
    uint64_t need[112]; int nn = 0;
    for (uint64_t m : live) {
        if (__builtin_popcountll(m & R_mask) < t_thresh) {
            uint64_t out = m & ~R_mask & ~occ;
            if (__builtin_popcountll(out) < 2) return false;
            need[nn++] = out;
        }
    }
    if (nn == 0) return true;
    uint64_t clo[64]={0}, chi[64]={0};
    for (int i=0;i<nn;i++){ uint64_t t=need[i]; while(t){int c=__builtin_ctzll(t);t&=t-1; if(i<64) clo[c]|=1ULL<<i; else chi[c]|=1ULL<<(i-64);} }
    uint64_t alo=(nn>=64)?~0ULL:((1ULL<<nn)-1ULL), ahi=(nn<=64)?0ULL:((1ULL<<(nn-64))-1ULL);
    uint64_t avail = ~occ & ~R_mask;
    int nodes = 0;
    auto dfs = [&](auto& self, uint64_t ulo, uint64_t uhi, uint64_t av) -> bool {
        if ((ulo|uhi)==0) return true;
        if (++nodes > node_lim) return false;
        int bn=100; uint64_t bm=0, t=ulo;
        while(t){ int i=__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;} }
        if(bn>2){ t=uhi; while(t){ int i=64+__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;} } }
        int ac[5], na=0; while(bm){ac[na++]=__builtin_ctzll(bm);bm&=bm-1;}
        struct Opt{int u,v; uint64_t hl,hh; int cnt;} o[10]; int no=0;
        for(int i=0;i<na;i++) for(int j=i+1;j<na;j++){
            uint64_t hl=clo[ac[i]]&clo[ac[j]]&ulo, hh=chi[ac[i]]&chi[ac[j]]&uhi;
            o[no++]={ac[i],ac[j],hl,hh,__builtin_popcountll(hl)+__builtin_popcountll(hh)};
        }
        sort(o,o+no,[](auto&a,auto&b){return a.cnt>b.cnt;});
        for(int k=0;k<no;k++){
            uint64_t bit=(1ULL<<o[k].u)|(1ULL<<o[k].v);
            if(self(self,ulo&~o[k].hl,uhi&~o[k].hh,av&~bit)) return true;
            if(nodes>node_lim) return false;
        }
        return false;
    };
    return dfs(dfs, alo, ahi, avail);
}

// Fast SA at (fw, fb) finding R (|R| = m) with outer pairing + Breaker winning!
bool try_sa_rh(uint64_t fw, uint64_t fb, bool bturn, int m, int sa_iters, int& out_E, uint64_t seed) {
    uint64_t occ = fw | fb;
    vector<uint64_t> live;
    for (uint64_t L : ALL_LINES) if (!(L & fw)) {
        if ((L & ~occ) == 0) return false;
        live.push_back(L);
    }
    vector<int> pool;
    for (int i=0;i<64;i++) if (!((occ>>i)&1ULL)) pool.push_back(i);
    if ((int)pool.size() < m) return false;

    // A line L can go into R if (L ∩ ~occ ⊆ R) (exact residual edge!) OR (|L ∩ R| >= 3) (pessimistic 3-edge!).
    // Otherwise it must be covered by outer pairs in (~occ & ~R)!
    auto can_be_rem = [&](uint64_t L, uint64_t R){
        uint64_t empty = L & ~occ;
        return ((empty & ~R) == 0) || (__builtin_popcountll(empty & R) >= 3);
    };
    auto cost = [&](uint64_t R){
        int c = 0;
        for (uint64_t L : live) {
            uint64_t empty = L & ~occ;
            if (!can_be_rem(L, R)) {
                int h = __builtin_popcountll(empty & R);
                c += 10 + max(0, 3 - h) * 4;
                if (__builtin_popcountll(empty & ~R) < 2) c += 1000;
            }
        }
        return c;
    };
    mt19937_64 rng(seed);
    for (int trial = 0; trial < 3; trial++) {
        vector<int> perm = pool;
        // Bias initial R toward cells in the most live lines with Black stones!
        shuffle(perm.begin(), perm.end(), rng);
        vector<int> inR(perm.begin(), perm.begin()+m), outR(perm.begin()+m, perm.end());
        uint64_t R = 0; for (int x : inR) R |= 1ULL << x;
        int cur = cost(R); double temp = 10.0;
        for (int it = 0; it < sa_iters; it++) {
            int ai = rng() % m, bi = rng() % outR.size();
            int a = inR[ai], b = outR[bi];
            uint64_t nR = (R ^ (1ULL<<a)) | (1ULL<<b);
            int nc = cost(nR);
            int diff = nc - cur;
            if (diff <= 0 || exp(-diff / max(0.2, temp)) > uniform_real_distribution<double>(0.0,1.0)(rng)) {
                R = nR; cur = nc; swap(inR[ai], outR[bi]);
                if (it % 10 == 0 || nc < 250) {
                    bool ok_sz = true;
                    vector<uint64_t> rem_l;
                    vector<uint64_t> out_l;
                    for (uint64_t L : live) {
                        uint64_t empty = L & ~occ;
                        if (can_be_rem(L, R)) rem_l.push_back(L);
                        else { out_l.push_back(L); if (__builtin_popcountll(empty & ~R) < 2) { ok_sz = false; break; } }
                    }
                    h_tot_try++; if(ok_sz) h_live_ok++; if(ok_sz && (int)rem_l.size()<=16){h_sz++; if(find_outer_pairing(out_l,occ,R,99,3000)){h_op++;
                        int map64[64]; int k=0; uint64_t t=R; while(t){map64[__builtin_ctzll(t)]=k++; t&=t-1;}
                        vector<uint32_t> edges;
                        for (uint64_t L : rem_l) {
                            uint64_t r = (L & ~occ) & R; uint32_t e = 0;
                            while(r){ e |= 1U<<map64[__builtin_ctzll(r)]; r&=r-1; }
                            edges.push_back(e);
                        }
                        MBSolver mb; mb.R_len = k; mb.limit = 40000;
                        if (mb.solve(0, 0, bturn, edges)) { h_mb++; out_E = (int)edges.size(); return true; } } }
                }
            }
            temp *= 0.999;
        }
    }
    return false;
}

int main() {
    init_lines();
    // Parse first 60 depth-1 C-nodes from sc8_11.txt!
    struct Case { uint64_t fw, fb; int orig_cost; };
    vector<Case> cases;
    ifstream fin("/Users/hkk/code/toys/wuziqi/solver9/sc8_11.txt");
    int r0,c0,w1,nb1,nst; fin >> r0 >> c0 >> w1 >> nb1 >> nst;
    string tok; for(int i=0;i<nb1;i++){ int b1,w2; fin >> tok >> b1 >> w2; }
    auto skip_node = [&](auto& self, uint64_t fw, uint64_t fb, int depth) -> int {
        string t; fin >> t;
        if (t == "P") {
            int w, np; fin >> w >> np; int u,v; for(int i=0;i<np;i++) fin >> u >> v;
            return 1;
        } else {
            int w, nc, nb; fin >> w >> nc >> nb;
            for(int i=0;i<nc;i++){ string vt; int d, np, u, v; fin >> vt >> d >> np; for(int j=0;j<np;j++) fin >> u >> v; }
            int s = nc;
            for(int i=0;i<nb;i++){
                string bt; int b, vid; fin >> bt >> b >> vid;
                if (vid < 0) s += self(self, fw|(1ULL<<w), fb|(1ULL<<b), depth+1);
            }
            if (depth == 1 && s >= 100 && cases.size() < 80) cases.push_back({fw, fb, s});
            return s;
        }
    };
    for(int i=0;i<nst;i++){
        uint64_t fw, fb; fin >> tok >> fw >> fb;
        skip_node(skip_node, fw, fb, 0);
    }
    printf("Loaded %zu real depth-1 bottleneck C-nodes from sc8_11.txt!\n", cases.size());
    int hit = 0, saved = 0, total = 0;
    auto t0 = chrono::steady_clock::now();
    atomic<size_t> idx{0}, ahit{0}, asaved{0}, atot{0};
    vector<thread> ts;
    for(int t=0;t<16;t++) ts.emplace_back([&](){
        while(true){
            size_t i = idx.fetch_add(1); if (i >= cases.size()) break;
            auto cs = cases[i]; atot += cs.orig_cost;
            // Try top 6 White moves w4 with fast SA (|R|=14, 1500 iters)!
            uint64_t occ = cs.fw | cs.fb;
            pair<int,int> ws[64]; int nw=0;
            for(int c=0;c<64;c++) if(!((occ>>c)&1ULL)){
                int s=0; for(uint64_t L:ALL_LINES) if(!(L&cs.fw)&&(L&(1ULL<<c))){ int bc=__builtin_popcountll(L&cs.fb); s+=1+bc*bc*15; }
                ws[nw++]={s,c};
            }
            sort(ws,ws+nw,[](auto&a,auto&b){return a.first>b.first;});
            bool ok = false; int best_E = 0, best_R = 12;
            for (int k=0;k<6 && !ok;k++) {
                uint64_t fw2 = cs.fw | (1ULL<<ws[k].second);
                for (int m : {10, 12, 14, 16, 18}) {
                    if (try_sa_rh(fw2, cs.fb, false, m, 4000, best_E, 0x12345ULL + i*97 + k*13 + m)) {
                        ok = true; best_R = m; break;
                    }
                }
            }
            if (ok) { ahit++; asaved += (cs.orig_cost - 1); }
            if (i < 16) printf("  [%2zu] orig=%4d leaves -> %s (|R|=%d |E|=%d)\n", i, cs.orig_cost, ok?"1-LEAF RESHYPER8!":"miss", best_R, best_E);
        }
    });
    for(auto& t:ts) t.join();
    double dt = chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    printf("\n=== SUMMARY (%.1fs): %zu / %zu (%.1f%%!!) CLOSED AS 1-LEAF RESHYPER8! | SAVED %zu / %zu leaves (%.1f%%!!) ===\n",
           dt, ahit.load(), cases.size(), 100.0*ahit.load()/cases.size(), asaved.load(), atot.load(), 100.0*asaved.load()/atot.load());
    printf("diag: try=%d live_ok=%d sz<=16=%d outer_ok=%d mb_ok=%d\n", h_tot_try.load(), h_live_ok.load(), h_sz.load(), h_op.load(), h_mb.load()); return 0;
}