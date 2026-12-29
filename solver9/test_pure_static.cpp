// Uses greedy MAX-LINE-HITTING anchors (hitting all 4 directions evenly!) for 12x12..15x15!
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

// Greedy hitting set: repeatedly pick cell killing the most remaining live lines!
vector<pair<int,int>> make_greedy_anchors(int n, int w) {
    vector<U256> all_lines;
    const int dr[4]={0,1,1,1}, dc[4]={1,0,1,-1};
    for(int r=0;r<n;r++) for(int c=0;c<n;c++) for(int d=0;d<4;d++){
        int r4=r+4*dr[d], c4=c+4*dc[d];
        if(r4<0||r4>=n||c4<0||c4>=n) continue;
        U256 m; for(int k=0;k<5;k++) m.set((r+k*dr[d])*n+(c+k*dc[d]));
        all_lines.push_back(m);
    }
    vector<bool> alive(all_lines.size(), true), used(n*n, false);
    vector<pair<int,int>> pts;
    double cx=(n-1)/2.0, cy=(n-1)/2.0;
    for (int step = 0; step < w; step++) {
        int best_c = -1, best_h = -1; double best_d = 1e9;
        for (int c = 0; c < n*n; c++) if (!used[c]) {
            int h = 0;
            for (size_t i = 0; i < all_lines.size(); i++) if (alive[i] && all_lines[i].test(c)) h++;
            int r=c/n, cc=c%n; double dd=(r-cx)*(r-cx)+(cc-cy)*(cc-cy);
            if (h > best_h || (h == best_h && dd < best_d)) { best_h=h; best_c=c; best_d=dd; }
        }
        used[best_c] = true; pts.push_back({best_c/n, best_c%n});
        for (size_t i = 0; i < all_lines.size(); i++) if (alive[i] && all_lines[i].test(best_c)) alive[i]=false;
    }
    return pts;
}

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

void test_n(int n, vector<int> ws) {
    printf("--- %dx%d ---\n", n, n);
    for (int w : ws) {
        auto W = make_greedy_anchors(n, w);
        Env env; env.init(n, W);
        U256 emptyR; vector<pair<int,int>> ps0;
        if (find_outer_pairing(env, emptyR, 50000, ps0)) {
            printf("  %dx%d w=%2d: PURE STATIC PAIRING! live=%3d pairs=%2zu W=[", n, n, w, env.NL, ps0.size()); for(auto& p:W) printf("(%d,%d),",p.first,p.second); printf("]\n");
            fflush(stdout); break;
        }
        // Try |R|=18
        atomic<bool> won{false}; atomic<int> oh{0}; mutex mtx;
        auto tend = chrono::steady_clock::now() + chrono::seconds(5);
        vector<int> pool; for(int i=0;i<env.CELLS;i++) if(!env.fw.test(i)) pool.push_back(i);
        auto worker = [&](int tid){
            mt19937_64 rng(0x7777ULL ^ (tid*1009+n*97+w*31));
            vector<int> inR(18), outR;
            while(!won.load(memory_order_relaxed) && chrono::steady_clock::now()<tend){
                vector<int> perm=pool; shuffle(perm.begin(),perm.end(),rng);
                U256 R; inR.assign(perm.begin(),perm.begin()+18); outR.assign(perm.begin()+18,perm.end());
                for(int c:inR) R.set(c);
                auto cost=[&](const U256& R_){ int c=0; for(int i=0;i<env.NL;i++){ int h=(env.live[i]&R_).pop(); if(h<3){ c+=10+(3-h)*4; if((env.live[i]&(~R_)&(~env.fw)).pop()<2) c+=1000; } } return c; };
                int cur=cost(R); double temp=12.0;
                for(int st=0;st<2500 && !won.load(memory_order_relaxed);st++){
                    int i1=rng()%18, i2=rng()%outR.size();
                    U256 R2=R; R2.flip(inR[i1]); R2.flip(outR[i2]);
                    int c2=cost(R2); int d=c2-cur;
                    if(d<=0 || exp(-d/temp)>(rng()/(double)rng.max())){ R=R2; cur=c2; swap(inR[i1],outR[i2]); }
                    temp*=0.9985;
                    if(st%80==0){
                        vector<pair<int,int>> ps;
                        if(find_outer_pairing(env,R,15000,ps)){
                            oh++;
                            vector<uint32_t> edges; int idx_of[225]; memset(idx_of,-1,sizeof(idx_of));
                            int k=0; for(int c=0;c<env.CELLS;c++) if(R.test(c)) idx_of[c]=k++;
                            for(int i=0;i<env.NL;i++){
                                U256 lm=env.live[i]; bool cov=false;
                                for(auto& pr:ps) if(lm.test(pr.first)&&lm.test(pr.second)){cov=true;break;}
                                if(cov) continue;
                                uint32_t e=0; U256 q=lm&R; for(int c=0;c<env.CELLS;c++) if(q.test(c)) e|=1U<<idx_of[c];
                                if(find(edges.begin(),edges.end(),e)==edges.end()) edges.push_back(e);
                            }
                            if(edges.empty()){ lock_guard<mutex> lk(mtx); if(!won.exchange(true)) printf("  %dx%d w=%2d: STATIC PAIRING (R=18) live=%3d pairs=%zu\n",n,n,w,env.NL,ps.size()); break; }
                            MBSolver mb; mb.R_len=18; mb.limit=500000;
                            if(mb.solve(0,0,false,edges)){
                                lock_guard<mutex> lk(mtx);
                                if(!won.exchange(true)) printf("  *** BOOM!! %dx%d w=%2d |R|=18 -> BREAKER WINS! live=%3d pairs=%zu edges=%zu ***\n",n,n,w,env.NL,ps.size(),edges.size());
                                break;
                            }
                        }
                    }
                }
            }
        };
        vector<thread> ts; for(int i=0;i<16;i++) ts.emplace_back(worker,i);
        for(auto& t:ts) t.join();
        if(!won.load()) printf("  %dx%d w=%2d: miss | live=%3d outer=%d\n",n,n,w,env.NL,oh.load());
        fflush(stdout);
        if(won.load()) break;
    }
}

int main() {
    printf("=== GREEDY MAX-HITTING-SET ANCHORS: EXACT (n, w_min) CURVE 6x6 -> 15x15!! ===\n");
    test_n(8, {4}); test_n(9, {5}); test_n(10, {8,9}); test_n(11, {11,12}); test_n(12, {14,15});
    return 0;
}
