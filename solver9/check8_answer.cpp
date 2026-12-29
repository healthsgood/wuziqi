// Ultra-lightweight (<30 MB RAM, 4 threads, zero disk output) scientific answer checker for 8x8!
// Tests `¬ BlackWin 8 (r0, c0)` across the 7 unchecked D4 reps:
//   (1,0), (2,0), (2,2), (3,0), (3,1), (3,2), (3,3)
// (We already have (0,0) pure Lean kernel + (1,1), (2,1) FAIL=0 C++ certs!)
// Does NOT build ValidCover trees or write multi-hundred-MB cert files — just answers YES/NO fast!
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <mutex>
#include <thread>
#include <unordered_set>
#include <vector>
using namespace std;

static const int N = 8, CELLS = 64;
vector<uint64_t> ALL_LINES;
void init_lines() {
    ALL_LINES.clear();
    const int dr[4]={0,1,1,1}, dc[4]={1,0,1,-1};
    for(int r=0;r<N;r++) for(int c=0;c<N;c++) for(int d=0;d<4;d++){
        int r4=r+4*dr[d], c4=c+4*dc[d]; if(r4<0||r4>=N||c4<0||c4>=N) continue;
        uint64_t m=0; for(int k=0;k<5;k++) m|=1ULL<<((r+k*dr[d])*N+(c+k*dc[d]));
        ALL_LINES.push_back(m);
    }
}
inline bool has_five(uint64_t m) { for(uint64_t L:ALL_LINES) if((L&m)==L) return true; return false; }
inline uint64_t canon_diag(uint64_t m) {
    uint64_t r=0; while(m){int i=__builtin_ctzll(m);m&=m-1;r|=1ULL<<((i%8)*8+(i/8));} return r;
}

bool find_sp(uint64_t fw, uint64_t fb, int node_lim) {
    if (has_five(fb)) return false;
    uint64_t need[112]; int nn = 0, occ = fw | fb;
    for (uint64_t m : ALL_LINES) {
        if (m & fw) continue;
        uint64_t out = m & ~occ;
        if (__builtin_popcountll(out) < 2) return false;
        need[nn++] = out;
    }
    if (nn == 0) return true;
    uint64_t clo[64]={0}, chi[64]={0};
    for (int i=0;i<nn;i++){ uint64_t t=need[i]; while(t){int c=__builtin_ctzll(t);t&=t-1; if(i<64) clo[c]|=1ULL<<i; else chi[c]|=1ULL<<(i-64);} }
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
        for(int i=0;i<na;i++)for(int j=i+1;j<na;j++){
            uint64_t hl=clo[ac[i]]&clo[ac[j]]&ulo, hh=chi[ac[i]]&chi[ac[j]]&uhi;
            o[no++]={ac[i],ac[j],hl,hh,__builtin_popcountll(hl)+__builtin_popcountll(hh)};
        }
        sort(o,o+no,[](auto&a,auto&b){return a.cnt>b.cnt;});
        for(int k=0;k<no;k++){
            uint64_t bit=(1ULL<<o[k].u)|(1ULL<<o[k].v);
            if(self(self,ulo&~o[k].hl,uhi&~o[k].hh,av&~bit)) return true;
            if(nodes>node_lim) return false;
        }
        return false;
    };
    return dfs(dfs,alo,ahi,avail);
}

bool find_w_sp(uint64_t fw, uint64_t fb, int w_lim, int nl) {
    if (has_five(fb)) return false;
    uint64_t occ = fw | fb, u4 = 0, u3 = 0;
    for (uint64_t L : ALL_LINES) if (!(L & fw)) {
        int bc = __builtin_popcountll(L & fb);
        if (bc >= 4) u4 |= (L & ~occ);
        else if (bc == 3) u3 |= (L & ~occ);
    }
    if (u4) {
        if (__builtin_popcountll(u4) > 1) return false;
        return find_sp(fw | (1ULL << __builtin_ctzll(u4)), fb, nl);
    }
    pair<int,int> cs[64]; int nc=0;
    for (int c=0;c<CELLS;c++) if (!((occ>>c)&1ULL)) {
        int s = ((u3>>c)&1ULL) ? 2000 : 0;
        for(uint64_t L:ALL_LINES) if(!(L&fw)&&(L&(1ULL<<c))) { int bc=__builtin_popcountll(L&fb); s += 1 + bc*bc*12; }
        cs[nc++]={s,c};
    }
    sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
    for (int k=0;k<min(nc,w_lim);k++) if (find_sp(fw | (1ULL << cs[k].second), fb, nl)) return true;
    return false;
}

bool solve_rec(uint64_t fw, uint64_t fb, int rem_d, uint64_t& nodes, uint64_t cap) {
    if (++nodes > cap) return false;
    if (has_five(fb)) return false;
    if (rem_d <= 0) return false;
    if (find_w_sp(fw, fb, (rem_d==1)?64:32, (rem_d==1)?25000:8000)) return true;
    if (rem_d == 1) return false;
    uint64_t occ = fw | fb, u4 = 0, u3 = 0;
    for (uint64_t L : ALL_LINES) if (!(L & fw)) {
        int bc = __builtin_popcountll(L & fb);
        if (bc >= 4) u4 |= (L & ~occ);
        else if (bc == 3) u3 |= (L & ~occ);
    }
    vector<int> wc;
    if (u4) {
        if (__builtin_popcountll(u4) > 1) return false;
        wc.push_back(__builtin_ctzll(u4));
    } else {
        pair<int,int> cs[64]; int nc=0;
        for (int c=0;c<CELLS;c++) if (!((occ>>c)&1ULL)) {
            int s = ((u3>>c)&1ULL) ? 2000 : 0;
            for (uint64_t L : ALL_LINES) if (!(L&fw) && (L&(1ULL<<c))) { int bc=__builtin_popcountll(L&fb); s += 1 + bc*bc*15; }
            cs[nc++] = {s, c};
        }
        sort(cs, cs+nc, [](auto&a,auto&b){return a.first>b.first;});
        int lim = (rem_d >= 3) ? 8 : 10;
        for (int k=0;k<lim && k<nc;k++) wc.push_back(cs[k].second);
    }
    for (int w : wc) {
        uint64_t fw2 = fw | (1ULL << w), occ2 = fw2 | fb;
        pair<int,int> bs[64]; int nb=0;
        for (int b=0;b<CELLS;b++) if (!((occ2>>b)&1ULL)) {
            int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw2)&&(L&(1ULL<<b))){ int bc=__builtin_popcountll(L&fb); s += 1 + bc*bc*15; }
            bs[nb++] = {s, b};
        }
        sort(bs, bs+nb, [](auto&a,auto&b){return a.first>b.first;});
        bool all_ok = true;
        for (int bi=0;bi<nb;bi++) {
            if (!solve_rec(fw2, fb | (1ULL<<bs[bi].second), rem_d - 1, nodes, cap)) { all_ok = false; break; }
        }
        if (all_ok) return true;
        if (nodes > cap) return false;
    }
    return false;
}

int pick_w2(uint64_t fb0, uint64_t fw1, int w1, int b1, bool diag_sym) {
    uint64_t fb1 = fb0 | (1ULL << b1), occ = fw1 | fb1;
    int def_w2 = (b1==36||w1==36) ? ((b1==28||w1==28) ? 35 : 28) : 36;
    uint64_t fw_def = fw1 | (1ULL << def_w2);
    int rem2 = 0;
    for (uint64_t L : ALL_LINES) if (!(L & fw_def) && __builtin_popcountll(L & fb1) >= 2) rem2++;
    if (rem2 == 0) return def_w2;
    int best_w = def_w2, best_sc = -1;
    for (int c=0;c<CELLS;c++) if (!((occ>>c)&1ULL)) {
        int kill2=0, kill1=0;
        for (uint64_t L : ALL_LINES) if (!(L & fw1)) {
            int bc = __builtin_popcountll(L & fb1);
            if (bc >= 2 && (L & (1ULL<<c))) kill2++;
            else if (bc == 1 && (L & (1ULL<<c))) kill1++;
        }
        if (kill2 == 0) continue;
        int r=c/8, col=c%8, cent=14-(abs(2*r-7)+abs(2*col-7));
        int sc = kill2*10000 + kill1*100 + cent + (c==def_w2?500:0) + ((diag_sym && c==36)?300:0);
        if (sc > best_sc) { best_sc = sc; best_w = c; }
    }
    return best_w;
}

struct PairHash { size_t operator()(const pair<uint64_t,uint64_t>& p) const { uint64_t h=p.first*0x9e3779b97f4a7c15ULL; h^=p.second+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2); return h; } };

void check_rep(int r0, int c0) {
    auto t0 = chrono::steady_clock::now();
    bool diag_sym = (r0 == c0);
    uint64_t fb0 = 1ULL << (r0*8 + c0);
    int w1 = (r0 == 3 && c0 == 3) ? 36 : 27;
    uint64_t fw1 = 1ULL << w1;
    unordered_set<pair<uint64_t,uint64_t>, PairHash> r2;
    for (int b1=0;b1<CELLS;b1++) if (!((fw1|fb0)&(1ULL<<b1))) {
        uint64_t fb1=fb0|(1ULL<<b1);
        int w2 = pick_w2(fb0, fw1, w1, b1, diag_sym);
        uint64_t fw2=fw1|(1ULL<<w2);
        for (int b2=0;b2<CELLS;b2++) if (!((fw2|fb1)&(1ULL<<b2))) {
            uint64_t fb2=fb1|(1ULL<<b2);
            if (diag_sym && w2==36) {
                uint64_t dfw=canon_diag(fw2), dfb=canon_diag(fb2);
                r2.insert((make_pair(dfw,dfb)<make_pair(fw2,fb2))?make_pair(dfw,dfb):make_pair(fw2,fb2));
            } else r2.insert({fw2,fb2});
        }
    }
    vector<pair<uint64_t,uint64_t>> vec(r2.begin(), r2.end());
    atomic<size_t> idx{0}, ok{0}, fail{0}, d1_ok{0};
    vector<pair<uint64_t,uint64_t>> fails; mutex fm;
    const int PREF[] = {37,44,28,35,21,42,29,43,20,34,12,33,19,26,38,52,30,51,11,25,18,45,36};
    // STRICTLY 4 threads so machine stays silent & responsive!
    vector<thread> ts;
    for (int t=0;t<4;t++) ts.emplace_back([&](){
        while (true) {
            size_t i = idx.fetch_add(1); if (i >= vec.size()) break;
            auto [fw2, fb2] = vec[i]; uint64_t occ = fw2 | fb2;
            uint64_t u3 = 0, u2 = 0;
            for (uint64_t L : ALL_LINES) if (!(L & fw2)) {
                int bc = __builtin_popcountll(L & fb2);
                if (bc >= 3) u3 |= (L & ~occ); else if (bc == 2) u2 |= (L & ~occ);
            }
            pair<int,int> cs[64]; int nc=0;
            for (int w3=0;w3<CELLS;w3++) if (!((occ>>w3)&1ULL)) {
                int s = ((u3>>w3)&1ULL?50000:0) + ((u2>>w3)&1ULL?5000:0);
                for (int p:PREF) if (p==w3) { s+=200; break; }
                for (uint64_t L : ALL_LINES) if (!(L&fw2)&&(L&(1ULL<<w3))) { int bc=__builtin_popcountll(L&fb2); s+=1+bc*bc*50; }
                cs[nc++]={s,w3};
            }
            sort(cs, cs+nc, [](auto&a,auto&b){return a.first>b.first;});
            // Try top 10 w3 candidates with fast depth<=1..3 check, fallback to depth<=4!
            bool solved = false; bool was_d1 = false;
            int lim_w = min(nc, 16);
            for (int k=0;k<lim_w && !solved;k++) {
                int w3 = cs[k].second;
                uint64_t fw3 = fw2 | (1ULL<<w3), o3 = fw3 | fb2;
                bool all_d1 = true;
                for (int b=0;b<CELLS;b++) if (!((o3>>b)&1ULL)) {
                    if (!find_w_sp(fw3, fb2|(1ULL<<b), 32, 3000)) { all_d1 = false; break; }
                }
                if (all_d1) { solved = true; was_d1 = true; break; }
            }
            if (!solved) {
                // Pick w3 with fewest d1 fails, solve recursively!
                int bf=999, bw=cs[0].second;
                for (int k=0;k<min(nc,14);k++) {
                    int w3=cs[k].second; uint64_t fw3=fw2|(1ULL<<w3), o3=fw3|fb2;
                    int nf=0; for(int b=0;b<CELLS;b++) if(!((o3>>b)&1ULL)) if(!find_w_sp(fw3,fb2|(1ULL<<b),24,2500)) if(++nf>=bf) break;
                    if (nf<bf) { bf=nf; bw=w3; }
                }
                uint64_t fw3 = fw2 | (1ULL<<bw), o3 = fw3 | fb2;
                bool all_ok = true;
                for (int b=0;b<CELLS;b++) if (!((o3>>b)&1ULL)) {
                    uint64_t fb3 = fb2 | (1ULL<<b), nd = 0;
                    if (find_w_sp(fw3, fb3, 64, 40000)) continue;
                    if (solve_rec(fw3, fb3, 2, nd, 15000)) continue;
                    nd = 0; if (solve_rec(fw3, fb3, 3, nd, 120000)) continue;
                    nd = 0; if (solve_rec(fw3, fb3, 4, nd, 500000)) continue;
                    all_ok = false; break;
                }
                solved = all_ok;
            }
            if (solved) { ok++; if (was_d1) d1_ok++; }
            else { fail++; lock_guard<mutex> lk(fm); fails.push_back({fw2,fb2}); }
        }
    });
    for (auto& t : ts) t.join();
    double dt = chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    printf("1.B(%d,%d) [%5.1fs] r2=%4zu | OK=%4zu (d1=%4zu) | FAIL=%3zu -> %s\n",
           r0, c0, dt, vec.size(), ok.load(), d1_ok.load(), fail.load(),
           fail.load()==0 ? "PROVED ¬BlackWin (C++)!" : "NEEDS DEEPER CHECK");
    fflush(stdout);
}

int main() {
    init_lines();
    printf("=== 8x8 LIGHTWEIGHT SCIENTIFIC CHECK (4 threads, <30 MB RAM, zero disk) ===\n");
    for (auto [r,c] : vector<pair<int,int>>{{1,0},{2,0},{3,0},{2,2},{3,1},{3,2},{3,3}})
        check_rep(r, c);
    return 0;
}
