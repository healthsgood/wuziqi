// Step 3 Finale: Probe 13x13, 14x14, and 15x15 ResHyper scaling!
// U256 (up to 15x15 = 225 <= 256 cells), Mask9 (up to 576 live lines)!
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

struct U256 {
    uint64_t w[4] = {0,0,0,0};
    bool any() const { return w[0]|w[1]|w[2]|w[3]; }
    int pop() const { return __builtin_popcountll(w[0])+__builtin_popcountll(w[1])+__builtin_popcountll(w[2])+__builtin_popcountll(w[3]); }
    void set(int i) { w[i>>6] |= 1ULL << (i & 63); }
    void flip(int i) { w[i>>6] ^= 1ULL << (i & 63); }
    bool test(int i) const { return (w[i>>6] >> (i & 63)) & 1ULL; }
    U256 operator&(const U256& o) const { return {{w[0]&o.w[0],w[1]&o.w[1],w[2]&o.w[2],w[3]&o.w[3]}}; }
    U256 operator~() const { return {{~w[0],~w[1],~w[2],~w[3]}}; }
};

struct Mask9 {
    uint64_t w[9] = {0};
    bool any() const { uint64_t x=0; for(int i=0;i<9;i++) x|=w[i]; return x!=0; }
    int pop() const { int c=0; for(int i=0;i<9;i++) c+=__builtin_popcountll(w[i]); return c; }
    void set(int i) { w[i>>6] |= 1ULL << (i & 63); }
    Mask9 operator&(const Mask9& o) const { Mask9 r; for(int i=0;i<9;i++) r.w[i]=w[i]&o.w[i]; return r; }
    Mask9 operator~() const { Mask9 r; for(int i=0;i<9;i++) r.w[i]=~w[i]; return r; }
};

struct Env {
    int N, CELLS, NL;
    U256 fw, all_m;
    vector<U256> live;
    void init(int n, const vector<pair<int,int>>& W) {
        N = n; CELLS = n * n; fw = {}; all_m = {};
        for (int i = 0; i < CELLS; i++) all_m.set(i);
        for (auto& p : W) fw.set(p.first * N + p.second);
        live.clear();
        const int dr[4]={0,1,1,1}, dc[4]={1,0,1,-1};
        for(int r=0;r<N;r++) for(int c=0;c<N;c++) for(int d=0;d<4;d++){
            int r4=r+4*dr[d], c4=c+4*dc[d];
            if(r4<0||r4>=N||c4<0||c4>=N) continue;
            U256 m; for(int k=0;k<5;k++) m.set((r+k*dr[d])*N+(c+k*dc[d]));
            if(!(m & fw).any()) live.push_back(m);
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

// Note: for large boards (13x13..15x15), pure greedy+tiny-backtrack outer pairing on ALL live lines with |w∩R|<3!
bool find_outer_pairing(const Env& env, U256 R_mask, int node_lim, vector<pair<int,int>>& out_ps) {
    static constexpr int MAXN = 576;
    U256 need[MAXN]; int nn = 0;
    for (int i = 0; i < env.NL; i++) {
        U256 m = env.live[i];
        if ((m & R_mask).pop() < 3) {
            U256 out = m & (~R_mask) & (~env.fw);
            if (out.pop() < 2) return false;
            if (nn >= MAXN) return false;
            need[nn++] = out;
        }
    }
    if (nn == 0) { out_ps.clear(); return true; }
    Mask9 cl[225];
    for (int i = 0; i < nn; i++) {
        for (int wi = 0; wi < 4; wi++) { uint64_t t = need[i].w[wi]; while (t) { int c=(wi<<6)+__builtin_ctzll(t); t&=t-1; cl[c].set(i); } }
    }
    Mask9 allu; for (int i = 0; i < nn; i++) allu.set(i);
    U256 avail = env.all_m & (~R_mask) & (~env.fw);
    int nodes = 0; pair<int,int> stk[120]; int depth = 0;
    auto dfs = [&](auto& self, Mask9 u, U256 av) -> bool {
        if (!u.any()) { out_ps.assign(stk, stk + depth); return true; }
        if (++nodes > node_lim) return false;
        int bn = 100; U256 bm;
        for (int wi = 0; wi < 9; wi++) {
            uint64_t t = u.w[wi];
            while (t) {
                int i = (wi<<6) + __builtin_ctzll(t); t &= t - 1;
                U256 r = need[i] & av; int cnt = r.pop();
                if (cnt < 2) return false;
                if (cnt < bn) { bn = cnt; bm = r; if (cnt == 2) goto picked; }
            }
        }
        picked:;
        int ac[5], na = 0;
        for (int wi = 0; wi < 4; wi++) { uint64_t t = bm.w[wi]; while (t) { ac[na++] = (wi<<6)+__builtin_ctzll(t); t &= t - 1; } }
        struct Opt { int u, v; Mask9 h; int cnt; } o[10]; int no = 0;
        for (int i = 0; i < na; i++) for (int j = i + 1; j < na; j++) {
            Mask9 h = cl[ac[i]] & cl[ac[j]] & u;
            o[no++] = {ac[i], ac[j], h, h.pop()};
        }
        sort(o, o + no, [](auto& a, auto& b){ return a.cnt > b.cnt; });
        for (int k = 0; k < no; k++) {
            U256 nav = av; nav.flip(o[k].u); nav.flip(o[k].v);
            stk[depth++] = {o[k].u, o[k].v};
            if (self(self, u & (~o[k].h), nav)) return true;
            depth--;
            if (nodes > node_lim) return false;
        }
        return false;
    };
    return dfs(dfs, allu, avail);
}

// Generate optimal knight/checkerboard-like spread anchor set inside [lo..hi]^2 of size k
vector<pair<int,int>> make_spread(int n, int margin, int w) {
    vector<pair<int,int>> pts;
    // Choose every cell satisfying (r + c) % 2 == 0 starting near center, spread with stride
    for (int r = margin; r < n - margin; r++)
        for (int c = margin; c < n - margin; c++)
            if ((r + c) % 2 == 0) pts.push_back({r, c});
    double cx = (n - 1) / 2.0, cy = (n - 1) / 2.0;
    sort(pts.begin(), pts.end(), [&](auto& a, auto& b){
        double da = (a.first-cx)*(a.first-cx) + (a.second-cy)*(a.second-cy);
        double db = (b.first-cx)*(b.first-cx) + (b.second-cy)*(b.second-cy);
        return da < db;
    });
    if ((int)pts.size() > w) pts.resize(w);
    return pts;
}

void optimize(const char* label, int n, vector<pair<int,int>> W, int m, double secs) {
    Env env; env.init(n, W);
    // Test pairing directly with R=0 first!
    U256 emptyR;
    vector<pair<int,int>> ps0;
    if (find_outer_pairing(env, emptyR, 50000, ps0)) {
        printf("  *** BOOM!! %s w=%zu (|R|=0!) -> PURE STATIC PAIRING (%zu pairs!) live=%d ***\n", label, W.size(), ps0.size(), env.NL);
        fflush(stdout); return;
    }
    atomic<bool> won{false};
    atomic<int> best_need{999}, outer_hits{0};
    mutex mtx;
    auto tend = chrono::steady_clock::now() + chrono::milliseconds((int)(secs*1000));
    vector<int> pool; for (int i = 0; i < env.CELLS; i++) if (!env.fw.test(i)) pool.push_back(i);
    auto worker = [&](int tid) {
        mt19937_64 rng(0x1515ULL ^ (tid * 1009 + n * 97 + m * 31 + W.size() * 17));
        vector<int> inR(m), outR;
        while (!won.load(memory_order_relaxed) && chrono::steady_clock::now() < tend) {
            vector<int> perm = pool; shuffle(perm.begin(), perm.end(), rng);
            U256 R; inR.assign(perm.begin(), perm.begin() + m); outR.assign(perm.begin() + m, perm.end());
            for (int c : inR) R.set(c);
            auto cost = [&](const U256& R_){
                int c=0; for(int i=0;i<env.NL;i++){ int h=(env.live[i]&R_).pop(); if(h<3){ c+=10+(3-h)*4; if((env.live[i]&(~R_)&(~env.fw)).pop()<2) c+=1000; } } return c;
            };
            int cur_cost = cost(R); double temp = 12.0;
            for (int step = 0; step < 2500 && !won.load(memory_order_relaxed); step++) {
                int i1 = rng() % m, i2 = rng() % outR.size();
                U256 R2 = R; R2.flip(inR[i1]); R2.flip(outR[i2]);
                int c2 = cost(R2); int d = c2 - cur_cost;
                if (d <= 0 || exp(-d / temp) > (rng() / (double)rng.max())) { R = R2; cur_cost = c2; swap(inR[i1], outR[i2]); }
                temp *= 0.9985;
                if (step % 100 == 0) {
                    vector<pair<int,int>> ps;
                    if (find_outer_pairing(env, R, 15000, ps)) {
                        outer_hits++;
                        vector<uint32_t> edges; int idx_of[225]; memset(idx_of, -1, sizeof(idx_of));
                        int k = 0; for (int c = 0; c < env.CELLS; c++) if (R.test(c)) idx_of[c] = k++;
                        for (int i = 0; i < env.NL; i++) {
                            U256 lm = env.live[i]; bool cov = false;
                            for (auto& pr : ps) if (lm.test(pr.first) && lm.test(pr.second)) { cov = true; break; }
                            if (cov) continue;
                            uint32_t e = 0; U256 q = lm & R;
                            for (int c = 0; c < env.CELLS; c++) if (q.test(c)) e |= 1U << idx_of[c];
                            if (find(edges.begin(), edges.end(), e) == edges.end()) edges.push_back(e);
                        }
                        if (edges.empty()) { lock_guard<mutex> lk(mtx); if (!won.exchange(true)) printf("  *** BOOM!! %s w=%zu |R|=%d -> STATIC PAIRING (%zu pairs!) ***\n", label, W.size(), m, ps.size()); break; }
                        MBSolver mb; mb.R_len = m; mb.limit = 500000;
                        if (mb.solve(0, 0, false, edges)) {
                            lock_guard<mutex> lk(mtx);
                            if (!won.exchange(true)) printf("  *** BOOM!! %s w=%zu |R|=%d -> BREAKER WINS! pairs=%zu edges=%zu live=%d ***\n", label, W.size(), m, ps.size(), edges.size(), env.NL);
                            break;
                        }
                    }
                }
            }
        }
    };
    vector<thread> ts; for (int i = 0; i < 16; i++) ts.emplace_back(worker, i);
    for (auto& t : ts) t.join();
    if (!won.load()) printf("  %s w=%zu |R|=%2d: miss | live=%d outer=%d\n", label, W.size(), m, env.NL, outer_hits.load());
    fflush(stdout);
}

int main() {
    printf("=== SCALING TO 15x15: CHECKERBOARD SPREAD ANCHORS! ===\n");
    // Pure checkerboard density test (also compare to known pairing thresholds!)
    optimize("12x12(cb) ", 12, make_spread(12, 1, 20), 18, 6.0);
    optimize("13x13(cb) ", 13, make_spread(13, 2, 24), 18, 8.0);
    optimize("13x13(cb) ", 13, make_spread(13, 1, 28), 18, 8.0);
    optimize("14x14(cb) ", 14, make_spread(14, 2, 32), 18, 8.0);
    optimize("15x15(cb) ", 15, make_spread(15, 2, 40), 18, 10.0);
    optimize("15x15(cb) ", 15, make_spread(15, 2, 48), 18, 10.0);
    return 0;
}
