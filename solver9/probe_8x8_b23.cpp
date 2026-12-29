// Step 2: Check 8x8 w=4,5,6 with 2-3 Black stones + Step 3: 12x12 ResHyper scaling!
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

struct U192 {
    uint64_t w[3] = {0,0,0};
    bool any() const { return w[0]|w[1]|w[2]; }
    int pop() const { return __builtin_popcountll(w[0])+__builtin_popcountll(w[1])+__builtin_popcountll(w[2]); }
    void set(int i) { w[i>>6] |= 1ULL << (i & 63); }
    void flip(int i) { w[i>>6] ^= 1ULL << (i & 63); }
    bool test(int i) const { return (w[i>>6] >> (i & 63)) & 1ULL; }
    U192 operator&(const U192& o) const { return {{w[0]&o.w[0], w[1]&o.w[1], w[2]&o.w[2]}}; }
    U192 operator|(const U192& o) const { return {{w[0]|o.w[0], w[1]|o.w[1], w[2]|o.w[2]}}; }
    U192 operator~() const { return {{~w[0], ~w[1], ~w[2]}}; }
};

struct Mask5 {
    uint64_t w[5] = {0,0,0,0,0};
    bool any() const { return w[0]|w[1]|w[2]|w[3]|w[4]; }
    int pop() const { return __builtin_popcountll(w[0])+__builtin_popcountll(w[1])+__builtin_popcountll(w[2])+__builtin_popcountll(w[3])+__builtin_popcountll(w[4]); }
    void set(int i) { w[i>>6] |= 1ULL << (i & 63); }
    Mask5 operator&(const Mask5& o) const { return {{w[0]&o.w[0],w[1]&o.w[1],w[2]&o.w[2],w[3]&o.w[3],w[4]&o.w[4]}}; }
    Mask5 operator~() const { return {{~w[0],~w[1],~w[2],~w[3],~w[4]}}; }
};

struct Env {
    int N, CELLS, NL;
    U192 fw, fb, occ, all_m;
    vector<U192> live;
    vector<int> live_need;
    void init(int n, const vector<pair<int,int>>& W, const vector<pair<int,int>>& B) {
        N = n; CELLS = n * n; fw = {}; fb = {}; all_m = {};
        for (int i = 0; i < CELLS; i++) all_m.set(i);
        for (auto& p : W) fw.set(p.first * N + p.second);
        for (auto& p : B) fb.set(p.first * N + p.second);
        occ = fw | fb;
        live.clear(); live_need.clear();
        const int dr[4]={0,1,1,1}, dc[4]={1,0,1,-1};
        for(int r=0;r<N;r++) for(int c=0;c<N;c++) for(int d=0;d<4;d++){
            int r4=r+4*dr[d], c4=c+4*dc[d];
            if(r4<0||r4>=N||c4<0||c4>=N) continue;
            U192 m; for(int k=0;k<5;k++) m.set((r+k*dr[d])*N+(c+k*dc[d]));
            if(!(m & fw).any()) { live.push_back(m); live_need.push_back(5 - (m & fb).pop()); }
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
        for (uint32_t e : cur) { if (e & bm) continue; if ((e & ~mm) == 0) return false; rem.push_back(e); }
        if (rem.empty()) return true;
        uint32_t emp = ((1U << R_len) - 1U) & ~(bm | mm);
        if (!emp) return false;
        uint64_t key = ((uint64_t)bm << 25) | ((uint64_t)mm << 1) | (bturn ? 1ULL : 0ULL);
        auto it = memo.find(key); if (it != memo.end()) return it->second != 0;
        if (bturn) {
            uint32_t forced = 0;
            for (uint32_t e : rem) { uint32_t av = e & emp; if (!av) { memo[key]=0; return false; } if ((av&(av-1))==0) forced|=av; }
            if (forced) { if ((forced&(forced-1))!=0) { memo[key]=0; return false; } bool r=solve(bm|forced,mm,false,rem); if(!timed_out) memo[key]=r?1:0; return r; }
            pair<int,uint32_t> cs[28]; int nc=0; uint32_t t=emp;
            while(t){ uint32_t bit=t&-t; t^=bit; int h=0; for(uint32_t e:rem) if(e&bit) h++; if(h) cs[nc++]={h,bit}; }
            sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
            for(int i=0;i<nc;i++){ if(solve(bm|cs[i].second,mm,false,rem)){ memo[key]=1; return true; } if(timed_out) return false; }
            memo[key]=0; return false;
        } else {
            pair<int,uint32_t> cs[28]; int nc=0; uint32_t pb=0, t=emp;
            while(t){ uint32_t bit=t&-t; t^=bit; int h=0; for(uint32_t e:rem) if(e&bit) h++; if(h) cs[nc++]={h,bit}; else pb=bit; }
            sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
            if(pb) cs[nc++]={0,pb};
            for(int i=0;i<nc;i++){ if(!solve(bm,mm|cs[i].second,true,rem)){ if(!timed_out) memo[key]=0; return false; } }
            memo[key]=1; return true;
        }
    }
};

bool find_outer_pairing(const Env& env, U192 R_mask, int t_thresh, int node_lim, vector<pair<int,int>>& out_ps) {
    static constexpr int MAXN = 320;
    U192 need[MAXN]; int nn = 0;
    for (int i = 0; i < env.NL; i++) {
        U192 m = env.live[i];
        int req = min(t_thresh, env.live_need[i]);
        if ((m & R_mask).pop() < req || (env.live_need[i] < 5 && (m & R_mask).pop() == 0)) {
            U192 out = m & (~R_mask) & (~env.occ);
            if (out.pop() < 2) return false;
            if (nn >= MAXN) return false;
            need[nn++] = out;
        }
    }
    if (nn == 0) { out_ps.clear(); return true; }
    Mask5 cl[144];
    for (int i = 0; i < nn; i++) {
        for (int wi = 0; wi < 3; wi++) { uint64_t t = need[i].w[wi]; while (t) { int c=(wi<<6)+__builtin_ctzll(t); t&=t-1; cl[c].set(i); } }
    }
    Mask5 allu; for (int i = 0; i < nn; i++) allu.set(i);
    U192 avail = env.all_m & (~R_mask) & (~env.occ);
    int nodes = 0; pair<int,int> stk[80]; int depth = 0;
    auto dfs = [&](auto& self, Mask5 u, U192 av) -> bool {
        if (!u.any()) { out_ps.assign(stk, stk + depth); return true; }
        if (++nodes > node_lim) return false;
        int bn = 100; U192 bm;
        for (int wi = 0; wi < 5; wi++) {
            uint64_t t = u.w[wi];
            while (t) {
                int i = (wi<<6) + __builtin_ctzll(t); t &= t - 1;
                U192 r = need[i] & av; int cnt = r.pop();
                if (cnt < 2) return false;
                if (cnt < bn) { bn = cnt; bm = r; if (cnt == 2) goto picked; }
            }
        }
        picked:;
        int ac[5], na = 0;
        for (int wi = 0; wi < 3; wi++) { uint64_t t = bm.w[wi]; while (t) { ac[na++] = (wi<<6)+__builtin_ctzll(t); t &= t - 1; } }
        struct Opt { int u, v; Mask5 h; int cnt; } o[10]; int no = 0;
        for (int i = 0; i < na; i++) for (int j = i + 1; j < na; j++) {
            Mask5 h = cl[ac[i]] & cl[ac[j]] & u;
            o[no++] = {ac[i], ac[j], h, h.pop()};
        }
        sort(o, o + no, [](auto& a, auto& b){ return a.cnt > b.cnt; });
        for (int k = 0; k < no; k++) {
            U192 nav = av; nav.flip(o[k].u); nav.flip(o[k].v);
            stk[depth++] = {o[k].u, o[k].v};
            if (self(self, u & (~o[k].h), nav)) return true;
            depth--;
            if (nodes > node_lim) return false;
        }
        return false;
    };
    return dfs(dfs, allu, avail);
}

int sa_cost(const Env& env, U192 R, int t) {
    int c = 0;
    for (int i = 0; i < env.NL; i++) {
        int h = (env.live[i] & R).pop();
        int req = min(t, env.live_need[i]);
        if (h < req || (env.live_need[i] < 5 && h == 0)) { c += 10 + (req - h) * 4; if ((env.live[i] & (~R) & (~env.occ)).pop() < 2) c += 1000; }
    }
    return c;
}

void optimize(const char* label, int n, vector<pair<int,int>> W, vector<pair<int,int>> B, int m, double secs) {
    Env env; env.init(n, W, B);
    atomic<bool> won{false};
    atomic<int> best_need{999}, outer_hits{0};
    mutex mtx;
    auto tend = chrono::steady_clock::now() + chrono::milliseconds((int)(secs*1000));
    vector<int> pool; for (int i = 0; i < env.CELLS; i++) if (!env.occ.test(i)) pool.push_back(i);
    auto worker = [&](int tid) {
        mt19937_64 rng(0x5a5aULL ^ (tid * 1009 + n * 97 + m * 31 + W.size() * 17 + B.size() * 5));
        vector<int> inR(m), outR;
        while (!won.load(memory_order_relaxed) && chrono::steady_clock::now() < tend) {
            vector<int> perm = pool; shuffle(perm.begin(), perm.end(), rng);
            U192 R; inR.assign(perm.begin(), perm.begin() + m); outR.assign(perm.begin() + m, perm.end());
            for (int c : inR) R.set(c);
            int cur_cost = sa_cost(env, R, 3); double temp = 12.0;
            for (int step = 0; step < 3000 && !won.load(memory_order_relaxed); step++) {
                int i1 = rng() % m, i2 = rng() % outR.size();
                int co = inR[i1], ci = outR[i2];
                U192 R2 = R; R2.flip(co); R2.flip(ci);
                int c2 = sa_cost(env, R2, 3); int d = c2 - cur_cost;
                if (d <= 0 || exp(-d / temp) > (rng() / (double)rng.max())) { R = R2; cur_cost = c2; inR[i1] = ci; outR[i2] = co; }
                temp *= 0.9985;
                if (step % 50 == 0 || d < 0) {
                    int nc = 0; bool bad = false;
                    for (int i = 0; i < env.NL; i++) {
                        int h = (env.live[i] & R).pop();
                        int req = min(3, env.live_need[i]);
                        if (h < req || (env.live_need[i] < 5 && h == 0)) { nc++; if ((env.live[i] & (~R) & (~env.occ)).pop() < 2) { bad = true; break; } }
                    }
                    if (!bad) {
                        int prev = best_need.load(); if (nc < prev) best_need.store(nc);
                        if (nc <= 160) {
                            vector<pair<int,int>> ps;
                            if (find_outer_pairing(env, R, 3, 20000, ps)) {
                                outer_hits++;
                                vector<uint32_t> edges; int idx_of[144]; memset(idx_of, -1, sizeof(idx_of));
                                int k = 0; for (int c = 0; c < env.CELLS; c++) if (R.test(c)) idx_of[c] = k++;
                                bool ok_e = true;
                                for (int i = 0; i < env.NL; i++) {
                                    U192 lm = env.live[i]; bool cov = false;
                                    for (auto& pr : ps) if (lm.test(pr.first) && lm.test(pr.second)) { cov = true; break; }
                                    if (cov) continue;
                                    uint32_t e = 0; U192 q = lm & R;
                                    for (int c = 0; c < env.CELLS; c++) if (q.test(c)) e |= 1U << idx_of[c];
                                    if (e == 0) { ok_e = false; break; }
                                    if (find(edges.begin(), edges.end(), e) == edges.end()) edges.push_back(e);
                                }
                                if (!ok_e) continue;
                                if (edges.empty()) { lock_guard<mutex> lk(mtx); if (!won.exchange(true)) printf("  *** BOOM!! %s |R|=%d -> STATIC PAIRING (%zu pairs!) ***\n", label, m, ps.size()); break; }
                                MBSolver mb; mb.R_len = m; mb.limit = 600000;
                                if (mb.solve(0, 0, false, edges)) {
                                    lock_guard<mutex> lk(mtx);
                                    if (!won.exchange(true)) {
                                        printf("  *** BOOM!! %s |R|=%d -> BREAKER WINS! pairs=%zu edges=%zu sizes=[", label, m, ps.size(), edges.size());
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
    if (!won.load()) printf("  %s |R|=%2d: miss | min_need=%d outer=%d\n", label, m, best_need.load(), outer_hits.load());
    fflush(stdout);
}

int main() {
    printf("=== 8x8 (w=5,6 with B=2,3) & 12x12 SCALING ===\n");
    optimize("8x8(w=5, B2)  ", 8, {{2,2},{3,4},{4,3},{5,5},{2,5}}, {{3,3},{4,4}}, 18, 6.0);
    optimize("8x8(w=5, B3)  ", 8, {{2,2},{3,4},{4,3},{5,5},{2,5}}, {{3,3},{4,4},{3,5}}, 18, 6.0);
    optimize("8x8(w=6, B3)  ", 8, {{2,2},{2,5},{3,4},{4,3},{5,2},{5,5}}, {{3,3},{4,4},{3,5}}, 18, 6.0);
    // 12x12 spread grids
    optimize("12x12(w=16)   ", 12, {{2,2},{2,5},{2,8},{3,10},{4,3},{4,7},{5,5},{5,9},{6,2},{6,6},{7,4},{7,8},{8,3},{8,7},{9,5},{9,9}}, {}, 18, 10.0);
    optimize("12x12(w=20)   ", 12, {{2,2},{2,5},{2,8},{2,9},{3,3},{3,6},{4,4},{4,7},{4,9},{5,2},{5,5},{5,8},{6,3},{6,6},{6,9},{7,4},{7,7},{8,2},{8,5},{8,8}}, {}, 18, 10.0);
    optimize("12x12(w=24)   ", 12, {{2,2},{2,4},{2,7},{2,9},{3,3},{3,5},{3,8},{4,2},{4,4},{4,6},{4,9},{5,3},{5,5},{5,7},{6,2},{6,4},{6,6},{6,9},{7,3},{7,5},{7,8},{8,2},{8,6},{8,9}}, {}, 18, 10.0);
    return 0;
}
