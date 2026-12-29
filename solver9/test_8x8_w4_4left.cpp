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
        int r4=r+4*dr[d], c4=c+4*dc[d];
        if(r4<0||r4>=N||c4<0||c4>=N) continue;
        uint64_t m=0; for(int k=0;k<5;k++) m|=1ULL<<((r+k*dr[d])*N+(c+k*dc[d]));
        ALL_LINES.push_back(m);
    }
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
    for (int i = 0; i < nn; i++) { uint64_t t=need[i]; while(t){int c=__builtin_ctzll(t);t&=t-1; if(i<64) clo[c]|=1ULL<<i; else chi[c]|=1ULL<<(i-64);} }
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
int main() {
    init_lines();
    // Wait! Even better: test how many pairs of (W = 4 anchors, B = 1+3 moves) fail static pairing!
    // First: for 1.B(0,0) + W4[0], print the exact 4 cells that failed!
    uint64_t W4 = (1ULL<<(3*8+3))|(1ULL<<(4*8+5))|(1ULL<<(5*8+4))|(1ULL<<(1*8+4));
    uint64_t B0 = 1ULL<<0;
    vector<int> bad;
    for(int c=0;c<CELLS;c++) {
        uint64_t b = 1ULL<<c;
        if (b & (W4|B0)) continue;
        vector<pair<int,int>> ps;
        if (!find_static_pairing(W4, B0|b, 50000, ps)) bad.push_back(c);
    }
    printf("1.B(0,0) + W4[0] + ANY 1 Black stone: %zu failures: ", bad.size());
    for(int c:bad) printf("(%d,%d) ", c/8, c%8);
    printf("\n");
    // Now test: with W = 5 stones (e.g. W4 + one more stone) vs ALL 2-Black-stone sets {B0, b1, b2}? No,
    // test if a 5-stone greedy wall kills ALL 1-Black-stone sets AND how many 2-Black-stone sets!
    vector<pair<int,int>> W5_list = {{3,3},{4,5},{5,4},{1,4},{4,3}};
    uint64_t W5 = W4 | (1ULL<<(4*8+3));
    int b1_fail=0;
    for(int c=0;c<CELLS;c++){
        uint64_t b=1ULL<<c; if(b&(W5|B0)) continue;
        vector<pair<int,int>> ps;
        if(!find_static_pairing(W5, B0|b, 20000, ps)) b1_fail++;
    }
    printf("1.B(0,0) + W5 + ANY 1 Black stone: %d failures!\n", b1_fail);
    // Test ALL 2-Black-stone combinations after 1.B(0,0) + W5 (and check if 1 extra White move fixes every failure!)
    int b2_tot=0, b2_pass=0, b2_fix1=0;
    for(int c1=0;c1<CELLS;c1++) for(int c2=c1+1;c2<CELLS;c2++){
        uint64_t m=(1ULL<<c1)|(1ULL<<c2); if(m&(W5|B0)) continue;
        b2_tot++;
        vector<pair<int,int>> ps;
        if(find_static_pairing(W5, B0|m, 5000, ps)) b2_pass++;
        else {
            // Try adding 1 White stone
            bool ok=false; uint64_t occ=W5|B0|m;
            for(int w=0;w<CELLS && !ok;w++){
                if((occ>>w)&1ULL) continue;
                if(find_static_pairing(W5|(1ULL<<w), B0|m, 2000, ps)) ok=true;
            }
            if(ok) b2_fix1++;
        }
    }
    printf("1.B(0,0) + W5 + ANY 2 Black stones: %d/%d direct static pairing, +%d fixed by 1 White move! (unfixed=%d)\n",
           b2_pass, b2_tot, b2_fix1, b2_tot - b2_pass - b2_fix1);
    return 0;
}
