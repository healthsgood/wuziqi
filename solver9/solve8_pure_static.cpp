// Try closing 8x8 ¬BlackWin for 1.B(r0,c0) with PURE STATIC PAIRING leaves!
// Strategy: whenever no static pairing exists yet, pick the White move that
// maximizes # of remaining lines killed (or picks next anchor from W4[0] if empty),
// recursing up to depth 4 (max 4 White moves → pure static pairing!).
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;

static const int N = 8, CELLS = 64;
vector<uint64_t> ALL_LINES;

void init_lines() {
    const int dr[4]={0,1,1,1}, dc[4]={1,0,1,-1};
    for(int r=0;r<N;r++) for(int c=0;c<N;c++) for(int d=0;d<4;d++){
        int r4=r+4*dr[d], c4=c+4*dc[d];
        if(r4<0||r4>=N||c4<0||c4>=N) continue;
        uint64_t m=0; for(int k=0;k<5;k++) m|=1ULL<<((r+k*dr[d])*N+(c+k*dc[d]));
        ALL_LINES.push_back(m);
    }
}

bool has_five(uint64_t m) {
    for (uint64_t L : ALL_LINES) if ((L & m) == L) return true;
    return false;
}

bool find_static_pairing(uint64_t fw, uint64_t fb, int node_lim, vector<pair<int,int>>& out_ps) {
    uint64_t need[112]; int nn = 0; uint64_t occ = fw | fb;
    for (uint64_t m : ALL_LINES) {
        if (m & fw) continue;
        uint64_t out = m & ~occ;
        if (__builtin_popcountll(out) < 2) return false;
        need[nn++] = out;
    }
    if (nn == 0) { out_ps.clear(); return true; }
    uint64_t clo[64]={0}, chi[64]={0};
    for (int i = 0; i < nn; i++) {
        uint64_t t = need[i];
        while (t) { int c=__builtin_ctzll(t); t&=t-1; if(i<64) clo[c]|=1ULL<<i; else chi[c]|=1ULL<<(i-64); }
    }
    uint64_t alo=(nn>=64)?~0ULL:((1ULL<<nn)-1ULL), ahi=(nn<=64)?0ULL:((1ULL<<(nn-64))-1ULL);
    uint64_t avail = ~occ; int nodes = 0; pair<int,int> stk[32]; int depth = 0;
    auto dfs=[&](auto& self, uint64_t ulo, uint64_t uhi, uint64_t av)->bool{
        if((ulo|uhi)==0){ out_ps.assign(stk,stk+depth); return true; }
        if(++nodes>node_lim) return false;
        int bn=100; uint64_t bm=0, t=ulo;
        while(t){int i=__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;}}
        if(bn>2){t=uhi;while(t){int i=64+__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;}}}
        int ac[5],na=0;while(bm){ac[na++]=__builtin_ctzll(bm);bm&=bm-1;}
        struct Opt{int u,v;uint64_t hl,hh;int cnt;} o[10]; int no=0;
        for(int i=0;i<na;i++)for(int j=i+1;j<na;j++){uint64_t hl=clo[ac[i]]&clo[ac[j]]&ulo,hh=chi[ac[i]]&chi[ac[j]]&uhi;o[no++]={ac[i],ac[j],hl,hh,__builtin_popcountll(hl)+__builtin_popcountll(hh)};}
        sort(o,o+no,[](auto&a,auto&b){return a.cnt>b.cnt;});
        for(int k=0;k<no;k++){uint64_t bit=(1ULL<<o[k].u)|(1ULL<<o[k].v);stk[depth++]={o[k].u,o[k].v};if(self(self,ulo&~o[k].hl,uhi&~o[k].hh,av&~bit))return true;depth--;if(nodes>node_lim)return false;}
        return false;
    };
    return dfs(dfs,alo,ahi,avail);
}

uint64_t g_leaves = 0, g_nodes = 0, g_limit = 300000;
int g_max_d = 0;

// Check if `fb` has a forced 4-threat (urgent block!)
int urgent_blocks(uint64_t fw, uint64_t fb, vector<int>& out_b) {
    uint64_t occ = fw | fb, u = 0;
    for (uint64_t L : ALL_LINES) {
        if (L & fw) continue;
        if (__builtin_popcountll(L & fb) >= 4) {
            uint64_t e = L & ~occ;
            if (!e) return -1; // already lost
            u |= e;
        }
    }
    while (u) { out_b.push_back(__builtin_ctzll(u)); u &= u - 1; }
    return (int)out_b.size();
}

// Returns true iff White prevents Black win from (fw, fb) with White to move!
bool solve_w(uint64_t fw, uint64_t fb, int rem_d, int cur_d) {
    if (++g_nodes > g_limit) return false;
    if (has_five(fb)) return false;
    vector<pair<int,int>> ps;
    if (find_static_pairing(fw, fb, 4000, ps)) {
        g_leaves++; if (cur_d > g_max_d) g_max_d = cur_d;
        return true;
    }
    if (rem_d == 0) return false;

    uint64_t occ = fw | fb;
    vector<int> cands;
    // If Black has 4-in-a-row threat, only blocking cells can work!
    vector<int> ub; int nu = urgent_blocks(fw, fb, ub);
    if (nu < 0) return false;
    if (nu > 0) {
        if (nu > 1) return false; // double 4!
        cands.push_back(ub[0]);
    } else {
        // Priority: anchor list W4 first if empty, then cells scoring high on (live lines killed + Black threats blocked)!
        static const int ANCH[8] = {3*8+3, 4*8+5, 5*8+4, 1*8+4, 4*8+4, 3*8+2, 2*8+3, 6*8+3};
        vector<pair<int,int>> scored;
        for (int c = 0; c < CELLS; c++) {
            if ((occ >> c) & 1ULL) continue;
            uint64_t bit = 1ULL << c;
            int sc = 0;
            for (uint64_t L : ALL_LINES) if (!(L & fw) && (L & bit)) {
                int bc = __builtin_popcountll(L & fb);
                sc += 1 + bc * bc * 6;
            }
            for (int a : ANCH) if (c == a) sc += 2;
            scored.push_back({sc, c});
        }
        sort(scored.begin(), scored.end(), [](auto&a,auto&b){return a.first>b.first;});
        int kmax = (rem_d >= 3) ? 8 : (rem_d == 2 ? 12 : 64);
        for (int i = 0; i < (int)scored.size() && i < kmax; i++) cands.push_back(scored[i].second);
    }

    // Try each candidate White move w
    for (int w : cands) {
        uint64_t fw2 = fw | (1ULL << w);
        // Quick check: if static pairing already works after w (0 Black moves!), done!
        if (find_static_pairing(fw2, fb, 4000, ps)) {
            g_leaves++; if (cur_d + 1 > g_max_d) g_max_d = cur_d + 1;
            return true;
        }
        if (rem_d == 1) continue;
        // Otherwise check ALL legal Black replies b!
        uint64_t occ2 = fw2 | fb;
        // Fail fast if ANY Black reply loses immediately or fails!
        // Sort Black replies most threatening FIRST!
        vector<pair<int,int>> bs;
        for (int b = 0; b < CELLS; b++) if (!((occ2 >> b) & 1ULL)) {
            uint64_t bit = 1ULL << b;
            int sc = 0;
            for (uint64_t L : ALL_LINES) if (!(L & fw2) && (L & bit)) {
                int bc = __builtin_popcountll(L & fb);
                sc += 1 + bc * bc * 10;
            }
            bs.push_back({sc, b});
        }
        sort(bs.begin(), bs.end(), [](auto&a,auto&b){return a.first>b.first;});
        bool all_ok = true;
        for (auto& pr : bs) {
            if (!solve_w(fw2, fb | (1ULL << pr.second), rem_d - 1, cur_d + 1)) {
                all_ok = false; break;
            }
        }
        if (all_ok) return true;
        if (g_nodes > g_limit) return false;
    }
    return false;
}

int main() {
    init_lines();
    printf("=== 8x8 PURE-STATIC-PAIRING DEPTH TEST (rem_d=4, 1.B=(0,0)!) ===\n");
    for (int d = 2; d <= 4; d++) {
        g_leaves = 0; g_nodes = 0; g_max_d = 0; g_limit = 500000;
        bool ok = solve_w(0, 1ULL << 0, d, 0);
        printf("  8x8 (0,0) depth=%d: %s | nodes=%llu leaves=%llu max_d=%d\n",
               d, ok ? "SOLVED!!" : "miss", (unsigned long long)g_nodes, (unsigned long long)g_leaves, g_max_d);
        fflush(stdout);
        if (ok) break;
    }
    return 0;
}
