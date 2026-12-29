// Test closing ALL 10 printed HARD states of 8x8 1.B(0,0) (which are ALL open-3s!)
// using recursive pure-static-pairing DFS with urgent 4-block AND open-3-block!
#include <algorithm>
#include <cstdint>
#include <cstdio>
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
bool has_five(uint64_t m) { for(uint64_t L:ALL_LINES) if((L&m)==L) return true; return false; }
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

uint64_t g_nodes = 0, g_leaves = 0;
bool solve_rec(uint64_t fw, uint64_t fb, int rem_d, uint64_t node_cap) {
    if (++g_nodes > node_cap) return false;
    if (has_five(fb)) return false;
    if (find_sp(fw, fb, 4000)) { g_leaves++; return true; }
    if (rem_d == 0) return false;
    uint64_t occ = fw | fb;
    // Generate candidate White moves: 4-block > 3-threat > high-scoring
    vector<int> wc;
    uint64_t u4 = 0, u3 = 0;
    for (uint64_t L : ALL_LINES) if (!(L & fw)) {
        int bc = __builtin_popcountll(L & fb);
        if (bc >= 4) u4 |= (L & ~occ);
        else if (bc == 3) u3 |= (L & ~occ);
    }
    if (u4) {
        if (__builtin_popcountll(u4) > 1) return false;
        wc.push_back(__builtin_ctzll(u4));
    } else {
        pair<int,int> cs[64]; int nc=0;
        for (int c=0;c<CELLS;c++) if (!((occ>>c)&1ULL)) {
            int s = ((u3>>c)&1ULL) ? 1000 : 0;
            for (uint64_t L : ALL_LINES) if (!(L&fw) && (L&(1ULL<<c))) s += 1 + 15*__builtin_popcountll(L&fb);
            cs[nc++] = {s, c};
        }
        sort(cs, cs+nc, [](auto&a,auto&b){return a.first>b.first;});
        int lim = (rem_d >= 3) ? 8 : (rem_d == 2 ? 12 : 64);
        for (int k=0;k<lim && k<nc;k++) wc.push_back(cs[k].second);
    }
    for (int w : wc) {
        uint64_t fw2 = fw | (1ULL << w);
        if (find_sp(fw2, fb, 5000)) { g_leaves++; return true; }
        if (rem_d == 1) continue;
        // Sort Black replies most threatening first!
        uint64_t occ2 = fw2 | fb;
        pair<int,int> bs[64]; int nb=0;
        for (int b=0;b<CELLS;b++) if (!((occ2>>b)&1ULL)) {
            int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw2)&&(L&(1ULL<<b))){ int bc=__builtin_popcountll(L&fb); s += 1 + bc*bc*15; }
            bs[nb++] = {s, b};
        }
        sort(bs, bs+nb, [](auto&a,auto&b){return a.first>b.first;});
        bool all_ok = true;
        for (int bi=0;bi<nb;bi++) {
            if (!solve_rec(fw2, fb | (1ULL<<bs[bi].second), rem_d - 1, node_cap)) { all_ok = false; break; }
        }
        if (all_ok) return true;
        if (g_nodes > node_cap) return false;
    }
    return false;
}

uint64_t mk(vector<pair<int,int>> v){ uint64_t m=0; for(auto& p:v) m|=1ULL<<(p.first*8+p.second); return m; }

int main() {
    init_lines();
    vector<pair<uint64_t,uint64_t>> hards = {
        {mk({{2,3},{3,3},{4,4}}), mk({{0,0},{3,6},{4,6},{5,6}})},
        {mk({{3,3},{4,4},{5,4}}), mk({{0,0},{3,5},{4,5},{5,5}})},
        {mk({{3,2},{3,3},{4,4}}), mk({{0,0},{3,7},{4,7},{5,7}})},
        {mk({{3,3},{3,4},{4,5}}), mk({{0,0},{3,5},{4,4},{5,3}})},
        {mk({{3,3},{3,4},{5,4}}), mk({{0,0},{4,4},{4,5},{4,6}})},
        {mk({{3,3},{4,4},{4,5}}), mk({{0,0},{3,6},{4,6},{6,6}})},
        {mk({{3,3},{3,4},{4,5}}), mk({{0,0},{3,1},{4,4},{5,3}})},
        {mk({{3,3},{3,4},{4,5}}), mk({{0,0},{4,4},{5,3},{5,5}})},
        {mk({{3,3},{3,4},{4,5}}), mk({{0,0},{4,4},{5,3},{6,2}})},
        {mk({{3,3},{3,4},{4,5}}), mk({{0,0},{4,4},{5,3},{5,4}})},
    };
    int solved = 0;
    for (size_t i = 0; i < hards.size(); i++) {
        g_nodes = 0; g_leaves = 0;
        bool ok = solve_rec(hards[i].first, hards[i].second, 3, 200000);
        printf("  HARD #%2zu (rem_d=3): %s | nodes=%6llu leaves=%5llu\n",
               i+1, ok ? "SOLVED!!" : "miss", (unsigned long long)g_nodes, (unsigned long long)g_leaves);
        if (ok) solved++;
    }
    printf("SUMMARY: %d / %zu HARD states SOLVED PURE STATIC PAIRING (depth <= 3)!\n", solved, hards.size());
    return 0;
}
