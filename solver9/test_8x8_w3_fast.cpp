// FAST early-abort White #3 search for 8x8 1.B(0,0)!
// Immediately breaks out of `b` loop when `out_fails >= cap`, AND tries top-12 W#4 first!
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
bool has_four_block(uint64_t fw, uint64_t fb, int& blk) {
    uint64_t occ = fw | fb;
    for (uint64_t L : ALL_LINES) if (!(L & fw) && __builtin_popcountll(L & fb) >= 4) {
        uint64_t e = L & ~occ; if (e) { blk = __builtin_ctzll(e); return true; }
    }
    return false;
}
// Early-abort check: stop the instant failures reach `max_f`!
int check_w3(uint64_t fw3, uint64_t fb, int max_f, int w4_lim, int nl) {
    uint64_t occ = fw3 | fb; int nf = 0;
    // Fast check: order b with highest Black threat FIRST so bad w3 aborts in 1ms!
    pair<int,int> bs[64]; int nb = 0;
    for (int b = 0; b < CELLS; b++) if (!((occ >> b) & 1ULL)) {
        int s = 0; for (uint64_t L : ALL_LINES) if (!(L & fw3) && (L & (1ULL<<b))) s += 1 + 20*__builtin_popcountll(L & fb);
        bs[nb++] = {s, b};
    }
    sort(bs, bs + nb, [](auto& a, auto& b){ return a.first > b.first; });
    for (int bi = 0; bi < nb; bi++) {
        uint64_t fb3 = fb | (1ULL << bs[bi].second), occ3 = fw3 | fb3;
        bool ok = false; int blk;
        if (has_four_block(fw3, fb3, blk)) {
            if (find_sp(fw3 | (1ULL << blk), fb3, nl)) ok = true;
        } else {
            pair<int,int> cs[64]; int nc=0;
            for (int c=0;c<CELLS;c++) if (!((occ3>>c)&1ULL)) {
                int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw3)&&(L&(1ULL<<c))) s += 1 + 12*__builtin_popcountll(L&fb3);
                cs[nc++]={s,c};
            }
            sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
            int lim = min(nc, w4_lim);
            for (int k=0;k<lim && !ok;k++) if (find_sp(fw3 | (1ULL << cs[k].second), fb3, nl)) ok = true;
        }
        if (!ok) { if (++nf >= max_f) return nf; }
    }
    return nf;
}
uint64_t canon_diag(uint64_t m) { uint64_t r=0; while(m){int i=__builtin_ctzll(m);m&=m-1;r|=1ULL<<((i%8)*8+(i/8));} return r; }
struct PairHash { size_t operator()(const pair<uint64_t,uint64_t>& p) const { uint64_t h=p.first*0x9e3779b97f4a7c15ULL; h^=p.second+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2); return h; } };

int main() {
    init_lines();
    unordered_set<pair<uint64_t,uint64_t>, PairHash> r2;
    uint64_t fw1 = 1ULL << (3*8+3), fb0 = 1ULL;
    for (int b1 = 0; b1 < CELLS; b1++) {
        if ((fw1 | fb0) & (1ULL << b1)) continue;
        uint64_t fb1 = fb0 | (1ULL << b1);
        uint64_t w2 = (b1 == 4*8+4) ? (3*8+4) : (4*8+4);
        uint64_t fw2 = fw1 | (1ULL << w2);
        for (int b2 = 0; b2 < CELLS; b2++) {
            if ((fw2 | fb1) & (1ULL << b2)) continue;
            uint64_t fb2 = fb1 | (1ULL << b2);
            uint64_t dfw = canon_diag(fw2), dfb = canon_diag(fb2);
            r2.insert((make_pair(dfw,dfb)<make_pair(fw2,fb2))?make_pair(dfw,dfb):make_pair(fw2,fb2));
        }
    }
    vector<pair<uint64_t,uint64_t>> vec(r2.begin(), r2.end());
    printf("FAST White #3 search on %zu round-2 states of 8x8 1.B(0,0)...\n", vec.size()); fflush(stdout);

    atomic<size_t> closed{0}, open{0}, tot_fails{0}, idx{0}, done{0};
    vector<int> best_f(vec.size(), 99), best_w(vec.size(), -1);
    const int PREF[] = {4*8+5, 5*8+4, 3*8+4, 4*8+3, 2*8+5, 5*8+2, 3*8+5, 5*8+3, 2*8+4, 4*8+2, 1*8+4, 4*8+1, 2*8+3, 3*8+2};
    vector<thread> ts;
    for (int t = 0; t < 16; t++) ts.emplace_back([&](){
        while (true) {
            size_t i = idx.fetch_add(1); if (i >= vec.size()) break;
            auto [fw2, fb2] = vec[i]; uint64_t occ = fw2 | fb2;
            int bf = 99, bw = -1;
            // Fast pass: try PREF with w4_lim=24, nl=3500!
            for (int w3 : PREF) {
                if ((occ >> w3) & 1ULL) continue;
                int nf = check_w3(fw2 | (1ULL << w3), fb2, min(bf, 5), 24, 3500);
                if (nf < bf) { bf = nf; bw = w3; if (bf == 0) break; }
            }
            if (bf > 0 && bw >= 0) {
                // Retry best candidate with FULL w4_lim=60, nl=8000!
                int nf = check_w3(fw2 | (1ULL << bw), fb2, bf, 60, 8000);
                if (nf < bf) bf = nf;
            }
            best_f[i] = bf; best_w[i] = bw;
            if (bf == 0) closed++; else { open++; tot_fails += bf; }
            size_t d = ++done;
            if (d % 200 == 0 || d == vec.size()) {
                printf("  progress %zu/%zu: closed=%zu (%.1f%%) open=%zu\n", d, vec.size(), closed.load(), 100.0*closed.load()/d, open.load());
                fflush(stdout);
            }
        }
    });
    for (auto& t : ts) t.join();
    printf("FINAL: %zu / %zu (%.2f%%!!) ROUND-2 STATES 100%% PURE STATIC PAIRING AT WHITE #4!\n",
           closed.load(), vec.size(), 100.0*closed.load()/vec.size());
    printf("  Only %zu open round-2 states remain (<= %zu failing b3 replies)!\n", open.load(), tot_fails.load());
    return 0;
}
