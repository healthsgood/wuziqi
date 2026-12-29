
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

struct U128 {
    uint64_t lo = 0, hi = 0;
    bool any() const { return lo | hi; }
    int pop() const { return __builtin_popcountll(lo) + __builtin_popcountll(hi); }
    void set(int i) { if (i < 64) lo |= 1ULL << i; else hi |= 1ULL << (i - 64); }
    void flip(int i) { if (i < 64) lo ^= 1ULL << i; else hi ^= 1ULL << (i - 64); }
    bool test(int i) const { return (i < 64) ? ((lo >> i) & 1ULL) : ((hi >> (i - 64)) & 1ULL); }
    U128 operator&(const U128& o) const { return {lo & o.lo, hi & o.hi}; }
    U128 operator|(const U128& o) const { return {lo | o.lo, hi | o.hi}; }
    U128 operator~() const { return {~lo, ~hi}; }
    U128 operator^(const U128& o) const { return {lo ^ o.lo, hi ^ o.hi}; }
};

struct Env {
    int N, CELLS, NL;
    U128 fixed_w, all_m;
    vector<U128> live;
    void init(int n, const vector<pair<int,int>>& fw) {
        N = n; CELLS = n * n; fixed_w = {}; all_m = {};
        for (int i = 0; i < CELLS; i++) all_m.set(i);
        for (auto& p : fw) fixed_w.set(p.first * N + p.second);
        live.clear();
        const int dr[4]={0,1,1,1}, dc[4]={1,0,1,-1};
        for(int r=0;r<N;r++) for(int c=0;c<N;c++) for(int d=0;d<4;d++){
            int r4=r+4*dr[d], c4=c+4*dc[d];
            if(r4<0||r4>=N||c4<0||c4>=N) continue;
            U128 m; for(int k=0;k<5;k++) m.set((r+k*dr[d])*N+(c+k*dc[d]));
            if(!(m & fixed_w).any()) live.push_back(m);
        }
        NL = (int)live.size();
    }
};

struct MBSolver {
    int R_len;
    unordered_map<uint64_t, uint8_t> memo;
    uint64_t nodes = 0, limit = 600000;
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
            pair<int,uint32_t> cs[28]; int nc=0; uint32_t t=emp;
            while(t){ uint32_t bit=t&-t; t^=bit; int h=0; for(uint32_t e:rem) if(e&bit) h++; if(h) cs[nc++]={h,bit}; }
            sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
            for(int i=0;i<nc;i++){
                if(solve(bm|cs[i].second, mm, false, rem)){ memo[key]=1; return true; }
                if(timed_out) return false;
            }
            memo[key]=0; return false;
        } else {
            pair<int,uint32_t> cs[28]; int nc=0; uint32_t pb=0, t=emp;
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

struct Mask2 { uint64_t a=0, b=0; bool any() const { return a|b; } int pop() const { return __builtin_popcountll(a)+__builtin_popcountll(b); } void set(int i){ if(i<64) a|=1ULL<<i; else b|=1ULL<<(i-64); } Mask2 operator&(const Mask2& o) const { return {a&o.a, b&o.b}; } Mask2 operator~() const { return {~a, ~b}; } };

bool find_outer_pairing(const Env& env, U128 R_mask, int t_thresh, int node_lim, vector<pair<int,int>>& out_ps) {
    U128 need[128]; int nn = 0;
    for (int i = 0; i < env.NL; i++) {
        U128 m = env.live[i];
        if ((m & R_mask).pop() < t_thresh) {
            U128 out = m & (~R_mask) & (~env.fixed_w);
            if (out.pop() < 2) return false;
            if (nn >= 128) return false;
            need[nn++] = out;
        }
    }
    if (nn == 0) { out_ps.clear(); return true; }
    Mask2 cl[100];
    for (int i = 0; i < nn; i++) {
        for (int c = 0; c < env.CELLS; c++) if (need[i].test(c)) cl[c].set(i);
    }
    Mask2 allu; for (int i = 0; i < nn; i++) allu.set(i);
    U128 avail = env.all_m & (~R_mask) & (~env.fixed_w);
    int nodes = 0;
    pair<int,int> stk[50]; int depth = 0;
    auto dfs = [&](auto& self, Mask2 u, U128 av) -> bool {
        if (!u.any()) { out_ps.assign(stk, stk + depth); return true; }
        if (++nodes > node_lim) return false;
        int bn = 100; U128 bm;
        for (int i = 0; i < nn; i++) {
            if (!(i<64 ? ((u.a>>i)&1ULL) : ((u.b>>(i-64))&1ULL))) continue;
            U128 r = need[i] & av; int cnt = r.pop();
            if (cnt < 2) return false;
            if (cnt < bn) { bn = cnt; bm = r; if (cnt == 2) break; }
        }
        int ac[5], na = 0;
        uint64_t tl = bm.lo; while (tl) { ac[na++] = __builtin_ctzll(tl); tl &= tl - 1; }
        uint64_t th = bm.hi; while (th) { ac[na++] = 64 + __builtin_ctzll(th); th &= th - 1; }
        struct Opt { int u, v; Mask2 h; int cnt; } o[10]; int no = 0;
        for (int i = 0; i < na; i++) for (int j = i + 1; j < na; j++) {
            Mask2 h = cl[ac[i]] & cl[ac[j]] & u;
            o[no++] = {ac[i], ac[j], h, h.pop()};
        }
        sort(o, o + no, [](auto& a, auto& b){ return a.cnt > b.cnt; });
        for (int k = 0; k < no; k++) {
            U128 nav = av; nav.flip(o[k].u); nav.flip(o[k].v);
            stk[depth++] = {o[k].u, o[k].v};
            if (self(self, u & (~o[k].h), nav)) return true;
            depth--;
            if (nodes > node_lim) return false;
        }
        return false;
    };
    return dfs(dfs, allu, avail);
}

int sa_cost(const Env& env, U128 R, int t) {
    int c = 0;
    for (int i = 0; i < env.NL; i++) {
        int h = (env.live[i] & R).pop();
        if (h < t) {
            c += 10 + (t - h) * 4;
            if ((env.live[i] & (~R) & (~env.fixed_w)).pop() < 2) c += 1000;
        }
    }
    return c;
}

void optimize(const char* label, int n, vector<pair<int,int>> fw, int m, int t_thresh, double secs) {
    Env env; env.init(n, fw);
    atomic<bool> won{false};
    atomic<int> best_need{999}, outer_hits{0};
    atomic<uint64_t> sa_steps{0};
    mutex mtx;
    auto tend = chrono::steady_clock::now() + chrono::milliseconds((int)(secs*1000));
    vector<int> pool;
    for (int i = 0; i < env.CELLS; i++) if (!env.fixed_w.test(i)) pool.push_back(i);

    auto worker = [&](int tid) {
        mt19937_64 rng(0xbeefULL ^ (tid * 1009 + n * 97 + m * 31 + fw.size() * 17));
        vector<int> inR(m), outR;
        while (!won.load(memory_order_relaxed) && chrono::steady_clock::now() < tend) {
            vector<int> perm = pool; shuffle(perm.begin(), perm.end(), rng);
            U128 R;
            inR.assign(perm.begin(), perm.begin() + m);
            outR.assign(perm.begin() + m, perm.end());
            for (int c : inR) R.set(c);
            int cur_cost = sa_cost(env, R, t_thresh);
            double temp = 12.0;
            for (int step = 0; step < 3000 && !won.load(memory_order_relaxed); step++) {
                sa_steps++;
                int i1 = rng() % m, i2 = rng() % outR.size();
                int co = inR[i1], ci = outR[i2];
                U128 R2 = R; R2.flip(co); R2.flip(ci);
                int c2 = sa_cost(env, R2, t_thresh);
                int d = c2 - cur_cost;
                if (d <= 0 || exp(-d / temp) > (rng() / (double)rng.max())) {
                    R = R2; cur_cost = c2; inR[i1] = ci; outR[i2] = co;
                }
                temp *= 0.9985;
                if (step % 50 == 0 || d < 0) {
                    int nc = 0; bool bad = false;
                    for (int i = 0; i < env.NL; i++) {
                        int h = (env.live[i] & R).pop();
                        if (h < t_thresh) { nc++; if ((env.live[i] & (~R) & (~env.fixed_w)).pop() < 2) { bad = true; break; } }
                    }
                    if (!bad) {
                        int prev = best_need.load(); if (nc < prev) best_need.store(nc);
                        if (nc <= 70) {
                            vector<pair<int,int>> ps;
                            if (find_outer_pairing(env, R, t_thresh, 20000, ps)) {
                                outer_hits++;
                                vector<uint32_t> edges;
                                int idx_of[100]; memset(idx_of, -1, sizeof(idx_of));
                                int k = 0; for (int c = 0; c < env.CELLS; c++) if (R.test(c)) idx_of[c] = k++;
                                for (int i = 0; i < env.NL; i++) {
                                    U128 lm = env.live[i]; bool cov = false;
                                    for (auto& pr : ps) if (lm.test(pr.first) && lm.test(pr.second)) { cov = true; break; }
                                    if (cov) continue;
                                    uint32_t e = 0; U128 q = lm & R;
                                    for (int c = 0; c < env.CELLS; c++) if (q.test(c)) e |= 1U << idx_of[c];
                                    if (find(edges.begin(), edges.end(), e) == edges.end()) edges.push_back(e);
                                }
                                if (edges.empty()) {
                                    lock_guard<mutex> lk(mtx);
                                    if (!won.exchange(true)) printf("  *** BOOM!! %s |R|=%d -> STATIC PAIRING (%zu pairs!) ***\n", label, m, ps.size());
                                    break;
                                }
                                MBSolver mb; mb.R_len = m; mb.limit = 600000;
                                if (mb.solve(0, 0, false, edges)) {
                                    lock_guard<mutex> lk(mtx);
                                    if (!won.exchange(true)) {
                                        printf("  *** BOOM!! %s |R|=%d -> BREAKER WINS! pairs=%zu edges=%zu sizes=[",
                                               label, m, ps.size(), edges.size());
                                        for (auto e : edges) printf("%d,", __builtin_popcount(e));
                                        printf("] ***\n"); fflush(stdout);
                                    }
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }
    };
    vector<thread> ts; for (int i = 0; i < 16; i++) ts.emplace_back(worker, i);
    for (auto& t : ts) t.join();
    if (!won.load()) printf("  %s |R|=%2d: miss | min_need=%d outer=%d sa=%lluK\n", label, m, best_need.load(), outer_hits.load(), (unsigned long long)(sa_steps.load()/1000));
    fflush(stdout);
}

int main() {
    printf("=== 16-CORE SA RESIDUAL-HYPERGRAPH: ATTACKING 9x9!! ===\n");
    // 9x9 with 5-cross, 3x3 (minus corners), 3x3 center anchors!
    vector<pair<int,int>> cross5 = {{4,4},{3,4},{5,4},{4,3},{4,5}};
    vector<pair<int,int>> sq6    = {{3,3},{3,5},{5,3},{5,5},{4,4},{4,3}};
    vector<pair<int,int>> sq9    = {{3,3},{3,4},{3,5},{4,3},{4,4},{4,5},{5,3},{5,4},{5,5}};
    vector<pair<int,int>> diag7  = {{2,2},{3,3},{4,4},{5,5},{6,6},{3,5},{5,3}};
    optimize("9x9(cross5)", 9, cross5, 18, 3, 10.0);
    optimize("9x9(sq6)   ", 9, sq6,    18, 3, 10.0);
    optimize("9x9(diag7) ", 9, diag7,  16, 3, 10.0);
    optimize("9x9(sq9)   ", 9, sq9,    14, 3, 10.0);
    optimize("9x9(sq9)   ", 9, sq9,    16, 3, 10.0);
    optimize("9x9(sq9)   ", 9, sq9,    18, 3, 10.0);
    return 0;
}
