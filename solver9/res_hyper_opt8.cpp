// 16-core Simulated Annealing optimizer for the Residual-Hypergraph Pairing Theorem!
// Searches for a small residual set R (|R| = m) on n x n (7x7, 8x8, 9x9) such that:
//   (1) Every live Line5 with |w ∩ R| < t (t=3) can be covered by disjoint outer pairs P on V \ R,
//   (2) Breaker WINS the tiny Maker-Breaker game on (R, { w ∩ R | w uncovered by P })!
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <random>
#include <thread>
#include <unordered_map>
#include <vector>
using namespace std;

struct Env {
    int N, CELLS, NL;
    uint64_t fixed_w;
    vector<uint64_t> live;
    vector<vector<int>> cell_live;
    void init(int n, uint64_t fw) {
        N = n; CELLS = n * n; fixed_w = fw;
        live.clear(); cell_live.assign(CELLS, {});
        const int dr[4]={0,1,1,1}, dc[4]={1,0,1,-1};
        for(int r=0;r<N;r++) for(int c=0;c<N;c++) for(int d=0;d<4;d++){
            int r4=r+4*dr[d], c4=c+4*dc[d];
            if(r4<0||r4>=N||c4<0||c4>=N) continue;
            uint64_t m=0; for(int k=0;k<5;k++) m|=1ULL<<((r+k*dr[d])*N+(c+k*dc[d]));
            if(!(m & fw)) {
                int id = (int)live.size(); live.push_back(m);
                uint64_t t=m; while(t){ int i=__builtin_ctzll(t); t&=t-1; cell_live[i].push_back(id); }
            }
        }
        NL = (int)live.size();
    }
};

struct MBSolver {
    int R_len;
    unordered_map<uint64_t, uint8_t> memo;
    uint64_t nodes = 0, limit = 500000;
    bool timed_out = false;
    bool solve(uint32_t bm, uint32_t mm, bool bturn, const vector<uint32_t>& cur) {
        if (++nodes > limit) { timed_out = true; return false; }
        vector<uint32_t> rem; rem.reserve(cur.size());
        for (uint32_t e : cur) {
            if (e & bm) continue;
            if ((e & ~mm) == 0) return false;
            rem.push_back(e);
        }
        if (rem.empty()) return true;
        uint32_t emp = ((1U << R_len) - 1U) & ~(bm | mm);
        if (!emp) return false;
        uint64_t key = ((uint64_t)bm << 25) | ((uint64_t)mm << 1) | (bturn ? 1ULL : 0ULL);
        auto it = memo.find(key);
        if (it != memo.end()) return it->second != 0;
        if (bturn) {
            uint32_t forced = 0;
            for (uint32_t e : rem) {
                uint32_t av = e & emp;
                if (!av) { memo[key]=0; return false; }
                if ((av & (av-1)) == 0) forced |= av;
            }
            if (forced) {
                if ((forced & (forced-1)) != 0) { memo[key]=0; return false; }
                bool r = solve(bm | forced, mm, false, rem);
                if (!timed_out) memo[key] = r ? 1 : 0;
                return r;
            }
            pair<int,uint32_t> cs[24]; int nc=0; uint32_t t=emp;
            while(t){ uint32_t bit=t&-t; t^=bit; int h=0; for(uint32_t e:rem) if(e&bit) h++; if(h) cs[nc++]={h,bit}; }
            sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
            for(int i=0;i<nc;i++){
                if(solve(bm|cs[i].second, mm, false, rem)){ memo[key]=1; return true; }
                if(timed_out) return false;
            }
            memo[key]=0; return false;
        } else {
            pair<int,uint32_t> cs[24]; int nc=0; uint32_t pb=0, t=emp;
            while(t){ uint32_t bit=t&-t; t^=bit; int h=0; for(uint32_t e:rem) if(e&bit) h++; if(h) cs[nc++]={h,bit}; else pb=bit; }
            sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
            if(pb) cs[nc++]={0,pb};
            for(int i=0;i<nc;i++){
                if(!solve(bm, mm|cs[i].second, true, rem)){ if(!timed_out) memo[key]=0; return false; }
            }
            memo[key]=1; return true;
        }
    }
};

// Check outer pairing covering ALL live lines with |w ∩ R| < t_thresh!
bool find_outer_pairing(const Env& env, uint64_t R_mask, int t_thresh, int node_lim, vector<pair<int,int>>& out_ps) {
    uint64_t need[128]; int nn = 0;
    for (int i = 0; i < env.NL; i++) {
        uint64_t m = env.live[i];
        if (__builtin_popcountll(m & R_mask) < t_thresh) {
            uint64_t out = m & ~R_mask & ~env.fixed_w;
            if (__builtin_popcountll(out) < 2) return false;
            need[nn++] = out;
        }
    }
    if (nn == 0) { out_ps.clear(); return true; }
    uint64_t clo[64]={0}, chi[64]={0};
    for (int i = 0; i < nn; i++) {
        uint64_t t = need[i];
        while (t) { int c=__builtin_ctzll(t); t&=t-1; if(i<64) clo[c]|=1ULL<<i; else chi[c]|=1ULL<<(i-64); }
    }
    uint64_t alo = (nn>=64)?~0ULL:((1ULL<<nn)-1ULL);
    uint64_t ahi = (nn<=64)?0ULL:((nn==128)?~0ULL:((1ULL<<(nn-64))-1ULL));
    uint64_t avail = ((env.CELLS==64)?~0ULL:((1ULL<<env.CELLS)-1ULL)) & ~R_mask & ~env.fixed_w;
    int nodes = 0;
    pair<int,int> stk[32]; int depth = 0;
    auto dfs = [&](auto& self, uint64_t ulo, uint64_t uhi, uint64_t av) -> bool {
        if ((ulo|uhi)==0) { out_ps.assign(stk, stk+depth); return true; }
        if (++nodes > node_lim) return false;
        int bn=100; uint64_t bm=0;
        uint64_t t=ulo;
        while(t){ int i=__builtin_ctzll(t); t&=t-1; uint64_t r=need[i]&av; int c=__builtin_popcountll(r); if(c<2) return false; if(c<bn){bn=c;bm=r;if(c==2)break;} }
        if(bn>2){ t=uhi; while(t){ int i=64+__builtin_ctzll(t); t&=t-1; uint64_t r=need[i]&av; int c=__builtin_popcountll(r); if(c<2) return false; if(c<bn){bn=c;bm=r;if(c==2)break;} } }
        int ac[5], na=0; while(bm){ ac[na++]=__builtin_ctzll(bm); bm&=bm-1; }
        struct Opt{int u,v; uint64_t hl,hh; int cnt;} o[10]; int no=0;
        for(int i=0;i<na;i++) for(int j=i+1;j<na;j++){
            uint64_t hl=clo[ac[i]]&clo[ac[j]]&ulo, hh=chi[ac[i]]&chi[ac[j]]&uhi;
            o[no++]={ac[i],ac[j],hl,hh,__builtin_popcountll(hl)+__builtin_popcountll(hh)};
        }
        sort(o,o+no,[](auto&a,auto&b){return a.cnt>b.cnt;});
        for(int k=0;k<no;k++){
            uint64_t bit=(1ULL<<o[k].u)|(1ULL<<o[k].v);
            stk[depth++]={o[k].u,o[k].v};
            if(self(self,ulo&~o[k].hl,uhi&~o[k].hh,av&~bit)) return true;
            depth--;
            if(nodes>node_lim) return false;
        }
        return false;
    };
    return dfs(dfs, alo, ahi, avail);
}

// Objective for SA: minimize number of live lines with |w ∩ R| < t_thresh (and penalize deficit!)
inline int sa_cost(const Env& env, uint64_t R_mask, int t_thresh) {
    int c = 0;
    for (int i = 0; i < env.NL; i++) {
        int h = __builtin_popcountll(env.live[i] & R_mask);
        if (h < t_thresh) {
            c += 10 + (t_thresh - h) * 4;
            int out_empty = __builtin_popcountll(env.live[i] & ~R_mask & ~env.fixed_w);
            if (out_empty < 2) c += 1000;
        }
    }
    return c;
}

void optimize(int n, uint64_t fw, int m, int t_thresh, double secs) {
    Env env; env.init(n, fw);
    atomic<bool> won{false};
    atomic<int> best_need{999}, outer_hits{0};
    atomic<uint64_t> sa_steps{0};
    mutex mtx;
    auto tend = chrono::steady_clock::now() + chrono::milliseconds((int)(secs*1000));

    vector<int> pool;
    for (int i = 0; i < env.CELLS; i++) if (!((fw >> i) & 1ULL)) pool.push_back(i);

    auto worker = [&](int tid) {
        mt19937_64 rng(0x7f4a7c15ULL ^ (tid * 1009 + n * 97 + m * 31 + t_thresh * 7 + fw));
        vector<int> inR(m), outR;
        while (!won.load(memory_order_relaxed) && chrono::steady_clock::now() < tend) {
            // Random restart
            vector<int> perm = pool;
            shuffle(perm.begin(), perm.end(), rng);
            uint64_t R = 0;
            inR.assign(perm.begin(), perm.begin() + m);
            outR.assign(perm.begin() + m, perm.end());
            for (int c : inR) R |= 1ULL << c;
            int cur_cost = sa_cost(env, R, t_thresh);
            double temp = 12.0;

            for (int step = 0; step < 3000 && !won.load(memory_order_relaxed); step++) {
                sa_steps++;
                int i1 = rng() % m;
                int i2 = rng() % outR.size();
                int c_out = inR[i1], c_in = outR[i2];
                uint64_t R2 = (R ^ (1ULL << c_out)) | (1ULL << c_in);
                int c2 = sa_cost(env, R2, t_thresh);
                int d = c2 - cur_cost;
                if (d <= 0 || exp(-d / temp) > (rng() / (double)rng.max())) {
                    R = R2; cur_cost = c2;
                    inR[i1] = c_in; outR[i2] = c_out;
                }
                temp *= 0.9985;
                if (step % 40 == 0 || d < 0) {
                    int need_cnt = 0; bool bad = false;
                    for (int i = 0; i < env.NL; i++) {
                        int h = __builtin_popcountll(env.live[i] & R);
                        if (h < t_thresh) {
                            need_cnt++;
                            if (__builtin_popcountll(env.live[i] & ~R & ~fw) < 2) { bad = true; break; }
                        }
                    }
                    if (!bad) {
                        int prev = best_need.load();
                        if (need_cnt < prev) best_need.store(need_cnt);
                        // Try exact outer pairing!
                        vector<pair<int,int>> ps;
                        if (find_outer_pairing(env, R, t_thresh, 25000, ps)) {
                            outer_hits++;
                            // Build residual hypergraph edges
                            vector<uint32_t> edges;
                            int idx_of[64]; memset(idx_of, -1, sizeof(idx_of));
                            int k = 0; uint64_t t = R; while(t){ int c=__builtin_ctzll(t); t&=t-1; idx_of[c]=k++; }
                            for (int i = 0; i < env.NL; i++) {
                                uint64_t lm = env.live[i];
                                bool cov = false;
                                for (auto& pr : ps) if ((lm & (1ULL<<pr.first)) && (lm & (1ULL<<pr.second))) { cov=true; break; }
                                if (cov) continue;
                                uint32_t e = 0;
                                uint64_t q = lm & R; while(q){ int c=__builtin_ctzll(q); q&=q-1; e|=1U<<idx_of[c]; }
                                if (find(edges.begin(), edges.end(), e) == edges.end()) edges.push_back(e);
                            }
                            if (edges.empty()) {
                                lock_guard<mutex> lk(mtx);
                                if (!won.exchange(true)) {
                                    printf("  *** BOOM!! %dx%d |R|=%d t=%d -> STATIC PAIRING (%zu pairs, 0 edges!) ***\n", n, n, m, t_thresh, ps.size());
                                }
                                break;
                            }
                            MBSolver mb; mb.R_len = m; mb.limit = 800000;
                            bool ok = mb.solve(0, 0, false, edges);
                            if (ok) {
                                lock_guard<mutex> lk(mtx);
                                if (!won.exchange(true)) {
                                    printf("  *** BOOM!! %dx%d |R|=%d t=%d -> BREAKER WINS! pairs=%zu edges=%zu sizes=[",
                                           n, n, m, t_thresh, ps.size(), edges.size());
                                    for (auto e : edges) printf("%d,", __builtin_popcount(e));
                                    printf("] ***\n    R=[");
                                    uint64_t tr = R; while(tr){ int c=__builtin_ctzll(tr); tr&=tr-1; printf("(%d,%d),", c/n, c%n); }
                                    printf("]\n    P=[");
                                    for (auto& pr : ps) printf("((%d,%d),(%d,%d)),", pr.first/n, pr.first%n, pr.second/n, pr.second%n);
                                    printf("]\n");
                                    fflush(stdout);
                                }
                                break;
                            }
                        }
                    }
                }
            }
        }
    };
    vector<thread> ts; for (int i = 0; i < 16; i++) ts.emplace_back(worker, i);
    for (auto& t : ts) t.join();
    if (!won.load()) {
        printf("  %dx%d (w=%d) |R|=%2d t=%d: miss | min_need=%d outer_hits=%d sa=%lluK\n",
               n, n, __builtin_popcountll(fw), m, t_thresh, best_need.load(), outer_hits.load(), (unsigned long long)(sa_steps.load()/1000));
    }
    fflush(stdout);
}

int main() {
    printf("=== 16-CORE SA RESIDUAL-HYPERGRAPH: ATTACKING 8x8 (t=3!) ===\n");
    // 8x8 with 2 anchor White stones: (3,3),(4,4)
    uint64_t w2 = (1ULL<<(3*8+3)) | (1ULL<<(4*8+4));
    optimize(8, w2, 18, 3, 12.0);
    optimize(8, w2, 20, 3, 12.0);
    optimize(8, w2, 22, 3, 12.0);
    // 8x8 with 3 anchor White stones: (3,3),(4,4),(3,4) and (2,2),(3,3),(4,4)
    uint64_t w3a = w2 | (1ULL<<(3*8+4));
    optimize(8, w3a, 14, 3, 10.0);
    optimize(8, w3a, 16, 3, 10.0);
    optimize(8, w3a, 18, 3, 10.0);
    optimize(8, w3a, 20, 3, 10.0);
    // 8x8 with 4 symmetric center anchors (2x2 center square!)
    uint64_t w4 = (1ULL<<(3*8+3))|(1ULL<<(3*8+4))|(1ULL<<(4*8+3))|(1ULL<<(4*8+4));
    optimize(8, w4, 14, 3, 8.0);
    optimize(8, w4, 16, 3, 8.0);
    optimize(8, w4, 18, 3, 8.0);
    return 0;
}
