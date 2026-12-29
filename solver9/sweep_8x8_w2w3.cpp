// Sweep (w2, w3) anchor choices after 1.B(0,0), 2.W(3,3) to maximize
// White #4 PURE STATIC PAIRING closure rate (and find a near-100% plan!).
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <thread>
#include <unordered_set>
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

// Fast check: given fixed W3 = (w1, w2, w3), how many of 500 sampled (b1, b2, b3) triples
// can be closed by a SINGLE White #4 move?
void eval_w3(const char* nm, int w1, int w2, int w3) {
    uint64_t W3 = (1ULL<<w1)|(1ULL<<w2)|(1ULL<<w3);
    uint64_t B0 = 1ULL<<0;
    if (W3 & B0) return;
    // First check pure static pairing with ONE extra White move on (B0 + W3 + 0 extra B)!
    int open_b0 = 0;
    vector<int> pool; for(int i=1;i<CELLS;i++) if(!((W3>>i)&1ULL)) pool.push_back(i);
    // Test 600 random (b1,b2,b3) + check best White #4 (top 12)!
    // Also count how many w4 candidates close (B0 + W3 + 0 extra B) — measure of "slack"!
    int slack = 0;
    for(int c=0;c<CELLS;c++) if(!((W3|B0)&(1ULL<<c))) if(find_sp(W3|(1ULL<<c), B0, 3000)) slack++;
    // Fast determinism: test 400 random triples (b1,b2,b3)
    int ok = 0, tot = 400;
    uint64_t rng = 0x123456789abcdefULL ^ (w1*17 + w2*31 + w3*97);
    auto nxt = [&](){ rng ^= rng<<13; rng ^= rng>>7; rng ^= rng<<17; return rng; };
    for (int t = 0; t < tot; t++) {
        uint64_t fb = B0;
        for (int k = 0; k < 3; k++) {
            int i = nxt() % pool.size();
            while ((fb >> pool[i]) & 1ULL) i = (i + 1) % pool.size();
            fb |= 1ULL << pool[i];
        }
        uint64_t occ = W3 | fb;
        bool closed = false;
        // Check if ANY single w4 hits static pairing! (top 16 scored)
        pair<int,int> cs[64]; int nc=0;
        for (int c=0;c<CELLS;c++) if(!((occ>>c)&1ULL)){
            int s=0; for(uint64_t L:ALL_LINES) if(!(L&W3)&&(L&(1ULL<<c))) s += 1 + 12*__builtin_popcountll(L&fb);
            cs[nc++]={s,c};
        }
        sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
        for(int k=0;k<16 && k<nc && !closed;k++) if(find_sp(W3|(1ULL<<cs[k].second), fb, 2000)) closed = true;
        if (closed) ok++;
    }
    printf("  %-14s [(%d,%d),(%d,%d),(%d,%d)] slack=%2d -> W#4 close rate = %3d/%d (%.1f%%)\n",
           nm, w1/8,w1%8, w2/8,w2%8, w3/8,w3%8, slack, ok, tot, 100.0*ok/tot);
    fflush(stdout);
}

int main() {
    init_lines();
    printf("=== SWEEP W3 ANCHOR SETS FOR 8x8 1.B(0,0) ===\n");
    // W4[0] = (3,3),(4,5),(5,4),(1,4) — try all 4 subsets of size 3!
    eval_w3("W4\\(1,4)", 3*8+3, 4*8+5, 5*8+4);
    eval_w3("W4\\(5,4)", 3*8+3, 4*8+5, 1*8+4);
    eval_w3("W4\\(4,5)", 3*8+3, 5*8+4, 1*8+4);
    eval_w3("W4\\(3,3)", 4*8+5, 5*8+4, 1*8+4);
    // Symmetric + W4 picks!
    eval_w3("SYM+(4,5)", 3*8+3, 4*8+4, 4*8+5);
    eval_w3("SYM+(2,5)", 3*8+3, 4*8+4, 2*8+5);
    eval_w3("SYM+(1,4)", 3*8+3, 4*8+4, 1*8+4);
    eval_w3("SYM+(3,5)", 3*8+3, 4*8+4, 3*8+5);
    eval_w3("SYM+(4,6)", 3*8+3, 4*8+4, 4*8+6);
    eval_w3("SYM+(2,4)", 3*8+3, 4*8+4, 2*8+4);
    // Knight triples!
    eval_w3("KNT_A", 3*8+3, 4*8+5, 5*8+3);
    eval_w3("KNT_B", 3*8+3, 4*8+5, 1*8+3);
    eval_w3("KNT_C", 3*8+3, 2*8+5, 5*8+4);
    eval_w3("KNT_D", 3*8+3, 4*8+5, 5*8+2);
    eval_w3("KNT_E", 3*8+3, 4*8+5, 2*8+4);
    eval_w3("KNT_F", 3*8+3, 4*8+5, 6*8+3);
    // Spread triangles around center!
    eval_w3("SPR_A", 3*8+3, 4*8+4, 1*8+5);
    eval_w3("SPR_B", 3*8+3, 5*8+5, 2*8+4);
    eval_w3("SPR_C", 2*8+2, 4*8+5, 5*8+3);
    eval_w3("SPR_D", 3*8+4, 4*8+3, 5*8+5);
    eval_w3("SPR_E", 3*8+3, 4*8+5, 3*8+6);
    eval_w3("SPR_F", 3*8+3, 4*8+5, 6*8+4);
    eval_w3("COL_3", 2*8+3, 3*8+3, 4*8+3);
    eval_w3("COL_4", 2*8+4, 3*8+4, 4*8+4);
    return 0;
}
