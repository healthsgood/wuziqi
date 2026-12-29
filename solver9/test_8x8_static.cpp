
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;

static const int N = 8, CELLS = 64;
vector<uint64_t> build_all() {
    vector<uint64_t> v;
    const int dr[4]={0,1,1,1}, dc[4]={1,0,1,-1};
    for(int r=0;r<N;r++) for(int c=0;c<N;c++) for(int d=0;d<4;d++){
        int r4=r+4*dr[d], c4=c+4*dc[d];
        if(r4<0||r4>=N||c4<0||c4>=N) continue;
        uint64_t m=0; for(int k=0;k<5;k++) m|=1ULL<<((r+k*dr[d])*N+(c+k*dc[d]));
        v.push_back(m);
    }
    return v;
}
bool find_static_pairing(const vector<uint64_t>& all_lines, uint64_t fw, uint64_t fb, vector<pair<int,int>>& out_ps) {
    uint64_t need[96]; int nn = 0; uint64_t occ = fw | fb;
    for (uint64_t m : all_lines) {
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
        if(++nodes>50000) return false;
        int bn=100; uint64_t bm=0, t=ulo;
        while(t){int i=__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;}}
        if(bn>2){t=uhi;while(t){int i=64+__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;}}}
        int ac[5],na=0;while(bm){ac[na++]=__builtin_ctzll(bm);bm&=bm-1;}
        struct Opt{int u,v;uint64_t hl,hh;int cnt;} o[10]; int no=0;
        for(int i=0;i<na;i++)for(int j=i+1;j<na;j++){uint64_t hl=clo[ac[i]]&clo[ac[j]]&ulo,hh=chi[ac[i]]&chi[ac[j]]&uhi;o[no++]={ac[i],ac[j],hl,hh,__builtin_popcountll(hl)+__builtin_popcountll(hh)};}
        sort(o,o+no,[](auto&a,auto&b){return a.cnt>b.cnt;});
        for(int k=0;k<no;k++){uint64_t bit=(1ULL<<o[k].u)|(1ULL<<o[k].v);stk[depth++]={o[k].u,o[k].v};if(self(self,ulo&~o[k].hl,uhi&~o[k].hh,av&~bit))return true;depth--;if(nodes>50000)return false;}
        return false;
    };
    return dfs(dfs,alo,ahi,avail);
}
int main(){
    auto all = build_all();
    // Test: 8x8 with 1.B(r0,c0) — can a 4-stone (or 5-stone) White wall hit PURE STATIC PAIRING?
    int reps[10][2]={{0,0},{1,0},{1,1},{2,0},{2,1},{2,2},{3,0},{3,1},{3,2},{3,3}};
    // Candidate 4-stone White anchor sets (rotations/shifts of [(3,3),(4,5),(5,4),(1,4)] + walls)
    vector<vector<pair<int,int>>> W4 = {
        {{3,3},{4,5},{5,4},{1,4}},
        {{4,4},{3,2},{2,3},{6,3}},
        {{3,4},{4,2},{5,3},{1,3}},
        {{4,3},{3,5},{2,4},{6,4}},
        {{2,3},{3,3},{4,3},{5,3}},
        {{2,4},{3,4},{4,4},{5,4}},
        {{3,2},{3,3},{3,4},{3,5}},
        {{4,2},{4,3},{4,4},{4,5}},
    };
    for(auto& rp : reps){
        uint64_t fb = 1ULL << (rp[0]*N + rp[1]);
        bool hit = false;
        for(size_t wi=0; wi<W4.size(); wi++){
            uint64_t fw=0; for(auto& p:W4[wi]) fw|=1ULL<<(p.first*N+p.second);
            if(fw & fb) continue;
            vector<pair<int,int>> ps;
            if(find_static_pairing(all, fw, fb, ps)){
                printf("8x8 1.B(%d,%d): PURE STATIC PAIRING with W4[%zu] (%zu pairs, 0 edges!)\n", rp[0], rp[1], wi, ps.size());
                hit = true; break;
            }
        }
        if(!hit) printf("8x8 1.B(%d,%d): no W4 static pairing\n", rp[0], rp[1]);
    }
    // Also check: with TWO Black stones (B = 1.B + 3.B) and 4 White stones, what % of (b1,b2) hit pure static pairing?
    uint64_t fw = 0; for(auto& p:W4[0]) fw|=1ULL<<(p.first*N+p.second);
    int tot=0, ok=0;
    uint64_t b0 = 1ULL << (0*N+0);
    for(int c=0;c<CELLS;c++){ uint64_t b1=1ULL<<c; if((b1&fw)||(b1&b0)) continue; tot++; vector<pair<int,int>> ps; if(find_static_pairing(all, fw, b0|b1, ps)) ok++; }
    printf("8x8 1.B(0,0) + W4[0] + ANY 3.B: %d/%d PURE STATIC PAIRING!\n", ok, tot);
    return 0;
}
