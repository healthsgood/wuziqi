// Complete 100% pure-kernel certificate generator for 8x8 `¬ BlackWin 8 (r0, c0)`!
// Saves proof DAG to `solver9/c8_{r0}{c0}.txt` using:
//   - Round 1: w1 -> ALL legal b1 (diag-canonicalized when r0 == c0!)
//   - Round 2: w2 -> ALL legal b2 (deduped via transposition + diag symmetry!)
//   - Round 3: adaptive best w3 minimizing failing b3 replies!
//   - Leaves:
//       P fw fb pairs...           (pure static pairing via stepPair_sound!)
//       R fw fb w d R... E... ST   (optional? We prefer pure static pairing first!)
//       S fw fb w [b -> sub]...    (recursive step node — closes ALL HARD states!)
//
// In fact, since 9/10 hardest states already closed as PURE STATIC PAIRING at depth<=3,
// let's see if 100.000% of 1.B(0,0) closes as PURE STATIC PAIRING (ZERO ResHyper needed!)!
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <memory>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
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
bool has_five(uint64_t m) { for(uint64_t L:ALL_LINES) if((L&m)==L) return true; return false; }

bool find_sp(uint64_t fw, uint64_t fb, int node_lim, vector<pair<int,int>>& out_ps) {
    if (has_five(fb)) return false;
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

bool find_w_sp(uint64_t fw, uint64_t fb, int w_lim, int nl, int& out_w, vector<pair<int,int>>& out_ps) {
    if (has_five(fb)) return false;
    uint64_t occ = fw | fb, u4 = 0;
    for (uint64_t L : ALL_LINES) if (!(L & fw) && __builtin_popcountll(L & fb) >= 4) u4 |= (L & ~occ);
    if (u4) {
        if (__builtin_popcountll(u4) > 1) return false;
        int blk = __builtin_ctzll(u4);
        if (find_sp(fw | (1ULL << blk), fb, nl, out_ps)) { out_w = blk; return true; }
        return false;
    }
    pair<int,int> cs[64]; int nc=0;
    for (int c=0;c<CELLS;c++) if (!((occ>>c)&1ULL)) {
        int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw)&&(L&(1ULL<<c))) s += 1 + 12*__builtin_popcountll(L&fb);
        cs[nc++]={s,c};
    }
    sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
    int lim = min(nc, w_lim);
    for (int k=0;k<lim;k++) if (find_sp(fw | (1ULL << cs[k].second), fb, nl, out_ps)) { out_w = cs[k].second; return true; }
    return false;
}

struct Node {
    int kind; // 0 = stepPair(w, pairs), 1 = step(w, replies)
    int w;
    vector<pair<int,int>> pairs;
    vector<pair<int, unique_ptr<Node>>> reps;
};

// Pure static-pairing recursive solver with urgent 4-block + open-3 priority!
unique_ptr<Node> solve_rec(uint64_t fw, uint64_t fb, int rem_d, uint64_t& nodes, uint64_t cap, uint64_t& leaves) {
    if (++nodes > cap) return nullptr;
    if (has_five(fb)) return nullptr;
    if (rem_d <= 0) return nullptr;
    // First try immediate stepPair!
    int w_sp; vector<pair<int,int>> ps;
    int w_lim = (rem_d == 1) ? 64 : 64;
    int nl = (rem_d == 1) ? 12000 : 6000;
    if (find_w_sp(fw, fb, w_lim, nl, w_sp, ps)) {
        leaves++;
        auto nd = make_unique<Node>(); nd->kind = 0; nd->w = w_sp; nd->pairs = std::move(ps);
        return nd;
    }
    if (rem_d == 1) return nullptr;

    uint64_t occ = fw | fb;
    vector<int> wc;
    uint64_t u4 = 0, u3 = 0;
    for (uint64_t L : ALL_LINES) if (!(L & fw)) {
        int bc = __builtin_popcountll(L & fb);
        if (bc >= 4) u4 |= (L & ~occ);
        else if (bc == 3) u3 |= (L & ~occ);
    }
    if (u4) {
        if (__builtin_popcountll(u4) > 1) return nullptr;
        wc.push_back(__builtin_ctzll(u4));
    } else {
        pair<int,int> cs[64]; int nc=0;
        for (int c=0;c<CELLS;c++) if (!((occ>>c)&1ULL)) {
            int s = ((u3>>c)&1ULL) ? 1000 : 0;
            for (uint64_t L : ALL_LINES) if (!(L&fw) && (L&(1ULL<<c))) s += 1 + 15*__builtin_popcountll(L&fb);
            cs[nc++] = {s, c};
        }
        sort(cs, cs+nc, [](auto&a,auto&b){return a.first>b.first;});
        int lim = (rem_d >= 3) ? 10 : 12;
        for (int k=0;k<lim && k<nc;k++) wc.push_back(cs[k].second);
    }
    for (int w : wc) {
        uint64_t fw2 = fw | (1ULL << w), occ2 = fw2 | fb;
        // Sort Black replies most threatening FIRST for instant fail-fast!
        pair<int,int> bs[64]; int nb=0;
        for (int b=0;b<CELLS;b++) if (!((occ2>>b)&1ULL)) {
            int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw2)&&(L&(1ULL<<b))){ int bc=__builtin_popcountll(L&fb); s += 1 + bc*bc*15; }
            bs[nb++] = {s, b};
        }
        sort(bs, bs+nb, [](auto&a,auto&b){return a.first>b.first;});
        vector<pair<int, unique_ptr<Node>>> reps; reps.reserve(nb);
        bool all_ok = true;
        uint64_t save_l = leaves;
        for (int bi=0;bi<nb;bi++) {
            auto sub = solve_rec(fw2, fb | (1ULL<<bs[bi].second), rem_d - 1, nodes, cap, leaves);
            if (!sub) { all_ok = false; break; }
            reps.push_back({bs[bi].second, std::move(sub)});
        }
        if (all_ok) {
            auto nd = make_unique<Node>(); nd->kind = 1; nd->w = w; nd->reps = std::move(reps);
            return nd;
        }
        leaves = save_l;
        if (nodes > cap) return nullptr;
    }
    return nullptr;
}

uint64_t canon_diag(uint64_t m) { uint64_t r=0; while(m){int i=__builtin_ctzll(m);m&=m-1;r|=1ULL<<((i%8)*8+(i/8));} return r; }
struct PairHash { size_t operator()(const pair<uint64_t,uint64_t>& p) const { uint64_t h=p.first*0x9e3779b97f4a7c15ULL; h^=p.second+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2); return h; } };

void write_node(FILE* f, const Node* nd) {
    if (nd->kind == 0) {
        fprintf(f, "P %d %zu", nd->w, nd->pairs.size());
        for (auto& pr : nd->pairs) fprintf(f, " %d %d", pr.first, pr.second);
        fprintf(f, "\n");
    } else {
        fprintf(f, "S %d %zu\n", nd->w, nd->reps.size());
        for (auto& [b, sub] : nd->reps) {
            fprintf(f, "B %d\n", b);
            write_node(f, sub.get());
        }
    }
}

uint64_t count_leaves(const Node* nd) {
    if (nd->kind == 0) return 1;
    uint64_t s = 0; for (auto& [b, sub] : nd->reps) s += count_leaves(sub.get()); return s;
}

int main(int argc, char** argv) {
    init_lines();
    int r0 = (argc>=2) ? atoi(argv[1]) : 0, c0 = (argc>=3) ? atoi(argv[2]) : 0;
    auto t0 = chrono::steady_clock::now();
    bool diag_sym = (r0 == c0);
    uint64_t fb0 = 1ULL << (r0*8 + c0);
    int w1 = (r0 == 3 && c0 == 3) ? (4*8+4) : (3*8+3);
    uint64_t fw1 = 1ULL << w1;

    unordered_set<pair<uint64_t,uint64_t>, PairHash> r2;
    for(int b1=0;b1<CELLS;b1++){
        if((fw1|fb0)&(1ULL<<b1)) continue;
        uint64_t fb1=fb0|(1ULL<<b1);
        int w2 = (b1==4*8+4||w1==4*8+4)?((b1==3*8+4||w1==3*8+4)?(4*8+3):(3*8+4)):(4*8+4);
        uint64_t fw2=fw1|(1ULL<<w2);
        for(int b2=0;b2<CELLS;b2++){
            if((fw2|fb1)&(1ULL<<b2)) continue;
            uint64_t fb2=fb1|(1ULL<<b2);
            if(diag_sym && w2==4*8+4){
                uint64_t dfw=canon_diag(fw2), dfb=canon_diag(fb2);
                r2.insert((make_pair(dfw,dfb)<make_pair(fw2,fb2))?make_pair(dfw,dfb):make_pair(fw2,fb2));
            } else r2.insert({fw2,fb2});
        }
    }
    vector<pair<uint64_t,uint64_t>> vec(r2.begin(), r2.end());
    printf("=== 8x8 PURE-STATIC-PAIRING CERT GEN: 1.B(%d,%d) | r2=%zu (diag=%d) ===\n", r0, c0, vec.size(), (int)diag_sym);
    fflush(stdout);

    const int PREF[] = {4*8+5, 5*8+4, 3*8+4, 4*8+3, 2*8+5, 5*8+2, 3*8+5, 5*8+3, 2*8+4, 4*8+2, 1*8+4, 4*8+1, 2*8+3, 3*8+2, 4*8+6, 6*8+4, 3*8+6, 6*8+3};
    vector<unique_ptr<Node>> results(vec.size());
    atomic<size_t> idx{0}, done{0}, ok_cnt{0}, fail_cnt{0}, tot_leaves{0};
    mutex mtx;
    vector<size_t> failed_idx;

    vector<thread> ts;
    for(int t=0;t<16;t++) ts.emplace_back([&](){
        while(true){
            size_t i=idx.fetch_add(1); if(i>=vec.size()) break;
            auto [fw2,fb2]=vec[i]; uint64_t occ=fw2|fb2;
            // Pick best w3 minimizing failing b3 replies!
            int bf=999, bw=-1;
            for(int w3:PREF){
                if((occ>>w3)&1ULL) continue;
                uint64_t fw3=fw2|(1ULL<<w3), o3=fw3|fb2;
                int nf=0; vector<pair<int,int>> tmp;
                for(int b=0;b<CELLS;b++) if(!((o3>>b)&1ULL)){
                    int w4; if(!find_w_sp(fw3, fb2|(1ULL<<b), 32, 4000, w4, tmp)){ if(++nf>=bf) break; }
                }
                if(nf<bf){ bf=nf; bw=w3; if(bf==0) break; }
            }
            // Solve ALL b3 replies under bw!
            uint64_t fw3=fw2|(1ULL<<bw), o3=fw3|fb2;
            auto root = make_unique<Node>(); root->kind = 1; root->w = bw;
            bool ok = true;
            for(int b=0;b<CELLS;b++) if(!((o3>>b)&1ULL)){
                uint64_t fb3=fb2|(1ULL<<b), nodes=0, lv=0;
                unique_ptr<Node> sub;
                // Try depth 1 (pure SP at White #4), then depth 2, then depth 3, then depth 4!
                int w4; vector<pair<int,int>> ps;
                if(find_w_sp(fw3, fb3, 64, 15000, w4, ps)){
                    sub = make_unique<Node>(); sub->kind=0; sub->w=w4; sub->pairs=std::move(ps);
                } else {
                    sub = solve_rec(fw3, fb3, 2, nodes, 15000, lv);
                    if(!sub){ nodes=0; lv=0; sub = solve_rec(fw3, fb3, 3, nodes, 150000, lv); }
                    if(!sub){ nodes=0; lv=0; sub = solve_rec(fw3, fb3, 4, nodes, 600000, lv); }
                    if(!sub){ nodes=0; lv=0; sub = solve_rec(fw3, fb3, 5, nodes, 2000000, lv); }
                }
                if(!sub){ ok=false; break; }
                root->reps.push_back({b, std::move(sub)});
            }
            if(ok){
                tot_leaves += count_leaves(root.get());
                results[i] = std::move(root);
                ok_cnt++;
            } else {
                fail_cnt++;
                lock_guard<mutex> lk(mtx);
                failed_idx.push_back(i);
            }
            size_t d=++done;
            if(d%200==0 || d==vec.size()){
                double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
                printf("  [%.1fs] %zu/%zu | ok=%zu fail=%zu leaves=%llu\n",
                       dt, d, vec.size(), ok_cnt.load(), fail_cnt.load(), (unsigned long long)tot_leaves.load());
                fflush(stdout);
            }
        }
    });
    for(auto& t:ts) t.join();
    double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    printf("=== RESULT 1.B(%d,%d) in %.1fs: %zu / %zu OK (FAIL=%zu!) TOTAL LEAVES=%llu ===\n",
           r0, c0, dt, ok_cnt.load(), vec.size(), fail_cnt.load(), (unsigned long long)tot_leaves.load());
    if(fail_cnt.load() == 0){
        char path[256]; snprintf(path, sizeof(path), "/Users/hkk/code/toys/wuziqi/solver9/c8_%d%d.txt", r0, c0);
        FILE* f = fopen(path, "w");
        fprintf(f, "%d %d %d %zu\n", r0, c0, w1, vec.size());
        for(size_t i=0;i<vec.size();i++){
            fprintf(f, "STATE %llu %llu\n", (unsigned long long)vec[i].first, (unsigned long long)vec[i].second);
            write_node(f, results[i].get());
        }
        fclose(f);
        printf("  SAVED PROOF CERT: %s\n", path);
    }
    return 0;
}
