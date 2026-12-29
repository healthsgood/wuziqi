// Ultra-fast, zero-blowup pure-kernel 8x8 ValidCover certificate generator!
// Key upgrade over solve8_cover.cpp:
//   1. Adaptive w2(b1): whenever b1 aligns with b0 on an unblocked 5-cell line
//      (e.g. 1.B(1,1) 2.W(3,3) 3.B(1,3) or 1.B(2,2) 2.W(3,3) 3.B(2,3)),
//      White immediately picks the best blocking w2 on that line (instead of blindly
//      playing (4,4) and handing Black an open-3 / broken-3 at move 5!).
//   2. Keeps diag_sym whenever r0 == c0 && w2 == (4,4) — preserving half the states!
//   3. Prioritizes blocking unblocked Black 3-in-a-row (u3) and 4-in-a-row (u4) in w3!
//   4. Parallel Pass 2 (16 threads) over ALL w3 candidates if any r2 state ever fails.
//
// Format:
//   <r0> <c0> <w1> <nb1> <nst>
//   W2 <b1> <w2>            (nb1 lines)
//   STATE <fw2> <fb2>       (nst entries)
//   <node>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <memory>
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
inline uint64_t pair_mask(const vector<pair<int,int>>& ps) {
    uint64_t m = 0; for (auto& pr : ps) m |= (1ULL << pr.first) | (1ULL << pr.second); return m;
}
inline uint64_t canon_diag(uint64_t m) {
    uint64_t r=0; while(m){int i=__builtin_ctzll(m);m&=m-1;r|=1ULL<<((i%8)*8+(i/8));} return r;
}
inline int cell_diag(int i) { return (i % 8) * 8 + (i / 8); }

bool find_sp(uint64_t fw, uint64_t fb, uint64_t extra_forbid, uint64_t prefer_use,
             int node_lim, vector<pair<int,int>>& out_ps) {
    if (has_five(fb)) return false;
    uint64_t need[112]; int nn = 0;
    uint64_t occ = fw | fb;
    uint64_t avail = ~(occ | extra_forbid);
    for (uint64_t m : ALL_LINES) {
        if (m & fw) continue;
        uint64_t out = m & avail;
        if (__builtin_popcountll(out) < 2) return false;
        need[nn++] = out;
    }
    if (nn == 0) { out_ps.clear(); return true; }
    uint64_t clo[64]={0}, chi[64]={0};
    for (int i = 0; i < nn; i++) {
        uint64_t t=need[i];
        while(t){int c=__builtin_ctzll(t);t&=t-1; if(i<64) clo[c]|=1ULL<<i; else chi[c]|=1ULL<<(i-64);}
    }
    uint64_t alo=(nn>=64)?~0ULL:((1ULL<<nn)-1ULL), ahi=(nn<=64)?0ULL:((1ULL<<(nn-64))-1ULL);
    int nodes = 0; pair<int,int> stk[32]; int depth = 0;
    auto dfs=[&](auto& self, uint64_t ulo, uint64_t uhi, uint64_t av)->bool{
        if((ulo|uhi)==0){ out_ps.assign(stk,stk+depth); return true; }
        if(++nodes>node_lim) return false;
        int bn=100; uint64_t bm=0, t=ulo;
        while(t){int i=__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;}}
        if(bn>2){t=uhi;while(t){int i=64+__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;}}}
        int ac[5],na=0;while(bm){ac[na++]=__builtin_ctzll(bm);bm&=bm-1;}
        struct Opt{int u,v;uint64_t hl,hh;int score;} o[10]; int no=0;
        for(int i=0;i<na;i++)for(int j=i+1;j<na;j++){
            uint64_t hl=clo[ac[i]]&clo[ac[j]]&ulo, hh=chi[ac[i]]&chi[ac[j]]&uhi;
            int cnt = __builtin_popcountll(hl)+__builtin_popcountll(hh);
            int pb = ((prefer_use>>ac[i])&1ULL) + ((prefer_use>>ac[j])&1ULL);
            o[no++]={ac[i],ac[j],hl,hh,cnt*4 + pb*3};
        }
        sort(o,o+no,[](auto&a,auto&b){return a.score>b.score;});
        for(int k=0;k<no;k++){
            uint64_t bit=(1ULL<<o[k].u)|(1ULL<<o[k].v);
            stk[depth++]={o[k].u,o[k].v};
            if(self(self,ulo&~o[k].hl,uhi&~o[k].hh,av&~bit))return true;
            depth--;if(nodes>node_lim)return false;
        }
        return false;
    };
    return dfs(dfs,alo,ahi,avail);
}

bool find_w_sp(uint64_t fw, uint64_t fb, int w_lim, int nl, int& out_w, vector<pair<int,int>>& out_ps, uint64_t prefer_use=0) {
    if (has_five(fb)) return false;
    uint64_t occ = fw | fb, u4 = 0, u3 = 0;
    for (uint64_t L : ALL_LINES) if (!(L & fw)) {
        int bc = __builtin_popcountll(L & fb);
        if (bc >= 4) u4 |= (L & ~occ);
        else if (bc == 3) u3 |= (L & ~occ);
    }
    if (u4) {
        if (__builtin_popcountll(u4) > 1) return false;
        int blk = __builtin_ctzll(u4);
        if (find_sp(fw | (1ULL << blk), fb, 0, prefer_use, nl, out_ps)) { out_w = blk; return true; }
        return false;
    }
    pair<int,int> cs[64]; int nc=0;
    for (int c=0;c<CELLS;c++) if (!((occ>>c)&1ULL)) {
        int s = ((u3>>c)&1ULL) ? 2000 : 0;
        for(uint64_t L:ALL_LINES) if(!(L&fw)&&(L&(1ULL<<c))) { int bc=__builtin_popcountll(L&fb); s += 1 + bc*bc*12; }
        cs[nc++]={s,c};
    }
    sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
    int lim = min(nc, w_lim);
    for (int k=0;k<lim;k++) if (find_sp(fw | (1ULL << cs[k].second), fb, 0, prefer_use, nl, out_ps)) { out_w = cs[k].second; return true; }
    return false;
}

struct Node {
    int kind; // 0 = P(w, ps), 1 = C(w, covers, reps)
    int w;
    vector<pair<int,int>> pairs;
    vector<pair<int, vector<pair<int,int>>>> covers;
    vector<tuple<int, int, unique_ptr<Node>>> reps;
};

void build_covers(uint64_t fw2, uint64_t fb, vector<pair<int, vector<pair<int,int>>>>& covers,
                  vector<int>& b_vid, int nl_fast, int max_rounds) {
    uint64_t occ2 = fw2 | fb;
    uint64_t uncov = ~occ2;
    b_vid.assign(64, -1);
    uint64_t u4 = 0, u3 = 0;
    for (uint64_t L : ALL_LINES) if (!(L & fw2)) {
        int bc = __builtin_popcountll(L & fb);
        if (bc >= 4) u4 |= (L & ~occ2);
        else if (bc == 3) u3 |= (L & ~occ2);
    }
    if (__builtin_popcountll(u4) > 1) return;
    vector<int> ds;
    if (u4) {
        ds.push_back(__builtin_ctzll(u4));
    } else {
        pair<int,int> cs[64]; int nc=0;
        for (int c=0;c<CELLS;c++) if (!((occ2>>c)&1ULL)) {
            int s = ((u3>>c)&1ULL) ? 2000 : 0;
            for(uint64_t L:ALL_LINES) if(!(L&fw2)&&(L&(1ULL<<c))) { int bc=__builtin_popcountll(L&fb); s += 1 + bc*bc*12; }
            cs[nc++]={s,c};
        }
        sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
        for (int k=0;k<min(nc, 16);k++) ds.push_back(cs[k].second);
    }
    uint64_t covered = 0;
    for (int round = 0; round < max_rounds && uncov != 0; round++) {
        int n_uncov = __builtin_popcountll(uncov);
        if (n_uncov <= 3) break;
        int best_hit = 0, best_d = -1;
        vector<pair<int,int>> best_ps;
        if (round == 0 || round == 1) {
            for (int d : ds) {
                if ((occ2 >> d) & 1ULL) continue;
                vector<pair<int,int>> ps;
                if (find_sp(fw2 | (1ULL<<d), fb, 0, covered, nl_fast, ps)) {
                    uint64_t free_b = uncov & ~(pair_mask(ps) | (1ULL<<d));
                    int hit = __builtin_popcountll(free_b);
                    if (hit > best_hit) { best_hit = hit; best_d = d; best_ps = std::move(ps); }
                    if (round == 0 && hit >= 20) break;
                    if (round >= 1 && hit >= min(n_uncov, 18)) break;
                }
            }
        }
        if (n_uncov <= 24) {
            bool all_closed = false;
            for (int d : ds) {
                if ((occ2 >> d) & 1ULL) continue;
                if ((uncov >> d) & 1ULL) continue;
                vector<pair<int,int>> ps;
                if (find_sp(fw2 | (1ULL<<d), fb, uncov, covered, nl_fast * 2, ps)) {
                    best_hit = n_uncov; best_d = d; best_ps = std::move(ps); all_closed = true; break;
                }
            }
            if (!all_closed && best_hit < 3) {
                uint64_t half1 = 0, t = uncov; int cnt = 0;
                while (t) { int b = __builtin_ctzll(t); t &= t - 1; if ((cnt++ & 1) == 0) half1 |= 1ULL << b; }
                uint64_t half2 = uncov & ~half1;
                for (uint64_t sub : {half1, half2}) {
                    for (int d : ds) {
                        if ((occ2 >> d) & 1ULL) continue;
                        if ((sub >> d) & 1ULL) continue;
                        vector<pair<int,int>> ps;
                        if (find_sp(fw2 | (1ULL<<d), fb, sub, covered, nl_fast, ps)) {
                            uint64_t free_b = uncov & ~(pair_mask(ps) | (1ULL<<d));
                            int hit = __builtin_popcountll(free_b);
                            if (hit > best_hit) { best_hit = hit; best_d = d; best_ps = std::move(ps); }
                            break;
                        }
                    }
                }
            }
        }
        if (best_d < 0 || best_hit < 2) break;
        int vid = (int)covers.size();
        uint64_t free_b = uncov & ~(pair_mask(best_ps) | (1ULL<<best_d));
        covers.push_back({best_d, std::move(best_ps)});
        uint64_t t = free_b;
        while (t) { int b = __builtin_ctzll(t); t &= t - 1; b_vid[b] = vid; }
        uncov &= ~free_b;
        covered |= free_b;
    }
}

unique_ptr<Node> solve_rec(uint64_t fw, uint64_t fb, int rem_d, uint64_t& nodes, uint64_t cap,
                           uint64_t& check_calls, uint64_t& raw_leaves) {
    if (++nodes > cap) return nullptr;
    if (has_five(fb)) return nullptr;
    if (rem_d <= 0) return nullptr;

    int w_sp; vector<pair<int,int>> ps;
    int nl = (rem_d == 1) ? 25000 : 10000;
    if (find_w_sp(fw, fb, 64, nl, w_sp, ps)) {
        check_calls++; raw_leaves++;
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
            int s = ((u3>>c)&1ULL) ? 2000 : 0;
            for (uint64_t L : ALL_LINES) if (!(L&fw) && (L&(1ULL<<c))) { int bc=__builtin_popcountll(L&fb); s += 1 + bc*bc*15; }
            cs[nc++] = {s, c};
        }
        sort(cs, cs+nc, [](auto&a,auto&b){return a.first>b.first;});
        int lim = (rem_d >= 3) ? 10 : 12;
        for (int k=0;k<lim && k<nc;k++) wc.push_back(cs[k].second);
    }
    for (int w : wc) {
        uint64_t fw2 = fw | (1ULL << w), occ2 = fw2 | fb;
        vector<pair<int, vector<pair<int,int>>>> covers;
        vector<int> b_vid(64, -1);
        if (rem_d == 2) build_covers(fw2, fb, covers, b_vid, 1500, 6);

        pair<int,int> bs[64]; int nb=0;
        for (int b=0;b<CELLS;b++) if (!((occ2>>b)&1ULL) && b_vid[b] < 0) {
            int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw2)&&(L&(1ULL<<b))){ int bc=__builtin_popcountll(L&fb); s += 1 + bc*bc*15; }
            bs[nb++] = {s, b};
        }
        sort(bs, bs+nb, [](auto&a,auto&b){return a.first>b.first;});
        vector<tuple<int, int, unique_ptr<Node>>> reps;
        bool all_ok = true;
        uint64_t save_c = check_calls, save_r = raw_leaves;
        for (int b=0;b<CELLS;b++) if (!((occ2>>b)&1ULL) && b_vid[b] >= 0) {
            reps.emplace_back(b, b_vid[b], nullptr);
            raw_leaves++;
        }
        for (int bi=0;bi<nb;bi++) {
            auto sub = solve_rec(fw2, fb | (1ULL<<bs[bi].second), rem_d - 1, nodes, cap, check_calls, raw_leaves);
            if (!sub) { all_ok = false; break; }
            reps.emplace_back(bs[bi].second, -1, std::move(sub));
        }
        if (all_ok) {
            check_calls += covers.size();
            auto nd = make_unique<Node>(); nd->kind = 1; nd->w = w;
            nd->covers = std::move(covers);
            nd->reps = std::move(reps);
            return nd;
        }
        check_calls = save_c; raw_leaves = save_r;
        if (nodes > cap) return nullptr;
    }
    return nullptr;
}

struct PairHash { size_t operator()(const pair<uint64_t,uint64_t>& p) const { uint64_t h=p.first*0x9e3779b97f4a7c15ULL; h^=p.second+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2); return h; } };

void write_node(FILE* f, const Node* nd) {
    if (nd->kind == 0) {
        fprintf(f, "P %d %zu", nd->w, nd->pairs.size());
        for (auto& pr : nd->pairs) fprintf(f, " %d %d", pr.first, pr.second);
        fprintf(f, "\n");
    } else {
        fprintf(f, "C %d %zu %zu\n", nd->w, nd->covers.size(), nd->reps.size());
        for (auto& [d, ps] : nd->covers) {
            fprintf(f, "V %d %zu", d, ps.size());
            for (auto& pr : ps) fprintf(f, " %d %d", pr.first, pr.second);
            fprintf(f, "\n");
        }
        for (auto& [b, vid, sub] : nd->reps) {
            fprintf(f, "B %d %d\n", b, vid);
            if (vid < 0) write_node(f, sub.get());
        }
    }
}

// Pick adaptive w2(b1):
//   If default w2=(4,4) (or (3,4)/(4,3) if occupied) already leaves NO unblocked 2-in-a-row
//   for Black (or only harmless edge ones), keep it!
//   Otherwise, pick the empty cell on the shared Black line(s) that kills the MOST Black 2-in-a-row
//   windows (breaking ties by total unblocked windows killed + centrality)!
int pick_w2(uint64_t fb0, uint64_t fw1, int w1, int b1, bool diag_sym) {
    uint64_t fb1 = fb0 | (1ULL << b1);
    uint64_t occ = fw1 | fb1;
    int def_w2 = (b1==4*8+4||w1==4*8+4) ? ((b1==3*8+4||w1==3*8+4) ? (4*8+3) : (3*8+4)) : (4*8+4);

    // Check if Black has ANY unblocked 2-in-a-row line after def_w2!
    uint64_t fw_def = fw1 | (1ULL << def_w2);
    int rem2 = 0;
    for (uint64_t L : ALL_LINES) if (!(L & fw_def) && __builtin_popcountll(L & fb1) >= 2) rem2++;
    if (rem2 == 0) return def_w2;

    // Pick cell blocking the MOST Black 2-in-a-row unblocked lines (ties: most total unblocked lines + closer to center)!
    // NOTE: if def_w2 already blocks all 2-in-a-row lines, we kept it above.
    // Otherwise we pick the BEST blocker among empty cells on those lines!
    int best_w = def_w2, best_score = -1;
    for (int c = 0; c < CELLS; c++) {
        if ((occ >> c) & 1ULL) continue;
        int kill2 = 0, kill1 = 0, live2_after = 0;
        uint64_t fwc = fw1 | (1ULL << c);
        for (uint64_t L : ALL_LINES) if (!(L & fw1)) {
            int bc = __builtin_popcountll(L & fb1);
            if (bc >= 2) {
                if (L & (1ULL << c)) kill2++;
                else live2_after++;
            } else if (bc == 1 && (L & (1ULL << c))) kill1++;
        }
        if (kill2 == 0) continue;
        // Strongly prefer reducing live2_after to 0, then centrality!
        int r = c / 8, col = c % 8;
        int cent = 14 - (abs(2*r - 7) + abs(2*col - 7));
        int sc = kill2 * 10000 + kill1 * 100 + cent + (c == def_w2 ? 500 : 0);
        // Preserve diag_sym bonus if on diagonal (when r0==c0 and b1 is on diagonal)
        if (diag_sym && c == 4*8+4) sc += 300;
        (void)fwc; (void)live2_after;
        if (sc > best_score) { best_score = sc; best_w = c; }
    }
    return best_w;
}

int main(int argc, char** argv) {
    init_lines();
    int r0 = (argc>=2) ? atoi(argv[1]) : 0, c0 = (argc>=3) ? atoi(argv[2]) : 0;
    int save_flag = (argc>=4) ? atoi(argv[3]) : 1;
    auto t0 = chrono::steady_clock::now();
    bool diag_sym = (r0 == c0);
    uint64_t fb0 = 1ULL << (r0*8 + c0);
    int w1 = (r0 == 3 && c0 == 3) ? (4*8+4) : (3*8+3);
    uint64_t fw1 = 1ULL << w1;

    vector<pair<int,int>> w2_list;
    int adaptive_cnt = 0;
    unordered_set<pair<uint64_t,uint64_t>, PairHash> r2;
    for(int b1=0;b1<CELLS;b1++){
        if((fw1|fb0)&(1ULL<<b1)) continue;
        uint64_t fb1=fb0|(1ULL<<b1);
        int def_w2 = (b1==4*8+4||w1==4*8+4)?((b1==3*8+4||w1==3*8+4)?(4*8+3):(3*8+4)):(4*8+4);
        int w2 = pick_w2(fb0, fw1, w1, b1, diag_sym);
        if (w2 != def_w2) adaptive_cnt++;
        w2_list.push_back({b1, w2});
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
    printf("=== 8x8 SMART ADAPTIVE-W2 CERT GEN: 1.B(%d,%d) | adaptive_w2=%d/%zu | r2=%zu (diag=%d) ===\n",
           r0, c0, adaptive_cnt, w2_list.size(), vec.size(), (int)diag_sym);
    fflush(stdout);

    const int PREF[] = {4*8+5, 5*8+4, 3*8+4, 4*8+3, 2*8+5, 5*8+2, 3*8+5, 5*8+3, 2*8+4, 4*8+2, 1*8+4, 4*8+1, 2*8+3, 3*8+2, 4*8+6, 6*8+4, 3*8+6, 6*8+3, 1*8+3, 3*8+1, 2*8+2, 5*8+5, 4*8+4};
    vector<unique_ptr<Node>> results(vec.size());
    atomic<size_t> idx{0}, done{0}, ok_cnt{0}, fail_cnt{0}, tot_checks{0}, tot_raw{0};
    mutex fmtx; vector<size_t> failed_idx;

    auto solve_one_state = [&](uint64_t fw2, uint64_t fb2, bool deep, uint64_t& out_cc, uint64_t& out_rl) -> unique_ptr<Node> {
        uint64_t occ = fw2 | fb2;
        // Build ordered w3 candidates: ALL unblocked Black 2-in-a-row / 3-in-a-row blockers FIRST!
        vector<int> wc;
        uint64_t u2 = 0, u3 = 0;
        for (uint64_t L : ALL_LINES) if (!(L & fw2)) {
            int bc = __builtin_popcountll(L & fb2);
            if (bc >= 3) u3 |= (L & ~occ);
            else if (bc == 2) u2 |= (L & ~occ);
        }
        // Score every legal w3 for ordering when choosing best w3
        pair<int,int> cs[64]; int nc=0;
        for (int w3=0; w3<CELLS; w3++) if (!((occ>>w3)&1ULL)) {
            int s = 0;
            if ((u3 >> w3) & 1ULL) s += 50000;
            if ((u2 >> w3) & 1ULL) s += 5000;
            for (int p : PREF) if (p == w3) { s += 200; break; }
            for (uint64_t L : ALL_LINES) if (!(L&fw2) && (L&(1ULL<<w3))) { int bc=__builtin_popcountll(L&fb2); s += 1 + bc*bc*50; }
            cs[nc++] = {s, w3};
        }
        sort(cs, cs+nc, [](auto&a,auto&b){return a.first>b.first;});
        int scan_lim = deep ? nc : min(nc, 22);
        int bf = 999, bw = -1;
        vector<pair<int,int>> nf_list;
        for (int k=0; k<scan_lim; k++) {
            int w3 = cs[k].second;
            uint64_t fw3 = fw2 | (1ULL<<w3), o3 = fw3 | fb2;
            int nf = 0; vector<pair<int,int>> tmp;
            for (int b=0; b<CELLS; b++) if (!((o3>>b)&1ULL)) {
                int w4; if (!find_w_sp(fw3, fb2|(1ULL<<b), deep ? 32 : 24, deep ? 4000 : 2500, w4, tmp)) {
                    nf++;
                    if (!deep && nf >= bf) break;
                }
            }
            if (deep) nf_list.push_back({nf, w3});
            if (nf < bf) { bf = nf; bw = w3; if (bf == 0) break; }
        }
        vector<int> try_w;
        if (deep) {
            sort(nf_list.begin(), nf_list.end());
            for (int k=0; k<min((int)nf_list.size(), 10); k++) try_w.push_back(nf_list[k].second);
        } else {
            try_w.push_back(bw);
        }

        for (int w3 : try_w) {
            uint64_t fw3 = fw2 | (1ULL<<w3), o3 = fw3 | fb2;
            vector<pair<int, vector<pair<int,int>>>> covers;
            vector<int> b_vid(64, -1);
            build_covers(fw3, fb2, covers, b_vid, 3000, 10);
            auto root = make_unique<Node>(); root->kind = 1; root->w = w3;
            uint64_t cc = covers.size(), rl = 0;
            bool ok = true;
            for (int b=0; b<CELLS; b++) if (!((o3>>b)&1ULL)) {
                if (b_vid[b] >= 0) { root->reps.emplace_back(b, b_vid[b], nullptr); rl++; continue; }
                uint64_t fb3 = fb2 | (1ULL<<b), nodes = 0;
                unique_ptr<Node> sub; int w4; vector<pair<int,int>> ps;
                if (find_w_sp(fw3, fb3, 64, deep ? 150000 : 60000, w4, ps)) {
                    sub = make_unique<Node>(); sub->kind=0; sub->w=w4; sub->pairs=std::move(ps);
                    cc++; rl++;
                } else {
                    sub = solve_rec(fw3, fb3, 2, nodes, 20000, cc, rl);
                    if (!sub) { nodes=0; sub = solve_rec(fw3, fb3, 3, nodes, deep ? 300000 : 180000, cc, rl); }
                    if (!sub) { nodes=0; sub = solve_rec(fw3, fb3, 4, nodes, deep ? 1200000 : 600000, cc, rl); }
                    if (!sub && deep) { nodes=0; sub = solve_rec(fw3, fb3, 5, nodes, 3500000, cc, rl); }
                }
                if (!sub) { ok=false; break; }
                root->reps.emplace_back(b, -1, std::move(sub));
            }
            if (ok) { root->covers = std::move(covers); out_cc = cc; out_rl = rl; return root; }
        }
        return nullptr;
    };

    vector<thread> ts;
    for(int t=0;t<16;t++) ts.emplace_back([&](){
        while(true){
            size_t i=idx.fetch_add(1); if(i>=vec.size()) break;
            uint64_t cc=0, rl=0;
            auto nd = solve_one_state(vec[i].first, vec[i].second, false, cc, rl);
            if (nd) {
                tot_checks += cc; tot_raw += rl;
                results[i] = std::move(nd);
                ok_cnt++;
            } else {
                fail_cnt++;
                lock_guard<mutex> lk(fmtx); failed_idx.push_back(i);
            }
            size_t d=++done;
            if(d%250==0 || d==vec.size()){
                double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
                printf("  [%.1fs] %zu/%zu | ok=%zu fail=%zu | checkLeaf=%llu (vs raw=%llu -> %.2fx!)\n",
                       dt, d, vec.size(), ok_cnt.load(), fail_cnt.load(),
                       (unsigned long long)tot_checks.load(), (unsigned long long)tot_raw.load(),
                       (double)tot_raw.load() / max(1.0, (double)tot_checks.load()));
                fflush(stdout);
            }
        }
    });
    for(auto& t:ts) t.join();

    if (!failed_idx.empty()) {
        printf("  >>> PASS 2 (16 threads): retrying %zu failed states <<<\n", failed_idx.size());
        fflush(stdout);
        atomic<size_t> fidx{0};
        vector<thread> ts2;
        for (int t=0; t<16; t++) ts2.emplace_back([&](){
            while (true) {
                size_t k = fidx.fetch_add(1); if (k >= failed_idx.size()) break;
                size_t i = failed_idx[k];
                uint64_t cc=0, rl=0;
                auto nd = solve_one_state(vec[i].first, vec[i].second, true, cc, rl);
                if (nd) {
                    tot_checks += cc; tot_raw += rl;
                    results[i] = std::move(nd);
                    ok_cnt++; fail_cnt--;
                    printf("    PASS 2 SOLVED state %zu (fw=%llu fb=%llu) cc=%llu!\n",
                           i, (unsigned long long)vec[i].first, (unsigned long long)vec[i].second, (unsigned long long)cc);
                    fflush(stdout);
                } else {
                    printf("    STILL FAIL state %zu (fw=%llu fb=%llu)!\n",
                           i, (unsigned long long)vec[i].first, (unsigned long long)vec[i].second);
                    fflush(stdout);
                }
            }
        });
        for (auto& t : ts2) t.join();
    }

    double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    printf("=== RESULT 1.B(%d,%d) in %.1fs: %zu/%zu OK (FAIL=%zu) | checkLeaf=%llu raw=%llu (%.2fx!) ===\n",
           r0, c0, dt, ok_cnt.load(), vec.size(), fail_cnt.load(),
           (unsigned long long)tot_checks.load(), (unsigned long long)tot_raw.load(),
           (double)tot_raw.load() / max(1.0, (double)tot_checks.load()));
    if(save_flag && fail_cnt.load() == 0){
        char path[256]; snprintf(path, sizeof(path), "/Users/hkk/code/toys/wuziqi/solver9/sc8_%d%d.txt", r0, c0);
        FILE* f = fopen(path, "w");
        fprintf(f, "%d %d %d %zu %zu\n", r0, c0, w1, w2_list.size(), vec.size());
        for (auto& [b1, w2] : w2_list) fprintf(f, "W2 %d %d\n", b1, w2);
        for(size_t i=0;i<vec.size();i++){
            fprintf(f, "STATE %llu %llu\n", (unsigned long long)vec[i].first, (unsigned long long)vec[i].second);
            write_node(f, results[i].get());
        }
        fclose(f);
        printf("  SAVED SMART CERT: %s\n", path);
    }
    return (fail_cnt.load() == 0) ? 0 : 1;
}