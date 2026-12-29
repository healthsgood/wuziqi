// Ultra-compact pure-kernel 8x8 certificate generator using Pairing.Valid Set-Cover!
// Key idea:
//   At any S-node (fw, fb, w):
//     1. Try immediate static pairing at (fw|w, fb) -> 0 branching! ("L")
//     2. Otherwise, for the remaining legal b moves (fw2 = fw|w, occ2 = fw2|fb):
//        Find a small set of `(d, ps)` ValidCovers valid at (fw2|d, fb) whose FREE cells
//        `~occ2 & ~(pairMask(ps) | bit(d))` COVER as many remaining `b` moves as possible!
//        - Prefer `find_sp` that avoids currently uncovered `b` cells (soft/hard forbid)!
//        - Each ValidCover checks `checkLeaf` ONCE in Lean 4 kernel and covers ~15–26 `b` moves
//          in ~1 µs each via `stepPair_of_validCover`!
//     3. Any remaining `b` not covered by the set-cover (usually 0–6!) uses:
//        - single `P` leaf (`find_w_sp` with high `nl=60000`) OR
//        - recursive `S` node (depth 2..5)!
//
// File format per node:
//   C <w> <ncov> <nb>
//     <ncov> lines: V <d> <np> u0 v0 u1 v1 ...
//     <nb> lines:   B <b> <vid>        (if vid >= 0: covered by ValidCover #vid!)
//                   B <b> -1           (followed by recursive node!)
//   P <w> <np> u0 v0 ...               (single leaf)
//   S <w> <nr>                         (standard S node, only if ncov == 0)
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

// Find a static pairing for (fw, fb).
// `extra_forbid` cells are treated as UNAVAILABLE for pairing (so they stay FREE for ValidCover!).
// `prefer_use` cells get a small tiebreak bonus so we reuse already-covered cells inside pairs!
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
    uint64_t occ = fw | fb, u4 = 0;
    for (uint64_t L : ALL_LINES) if (!(L & fw) && __builtin_popcountll(L & fb) >= 4) u4 |= (L & ~occ);
    if (u4) {
        if (__builtin_popcountll(u4) > 1) return false;
        int blk = __builtin_ctzll(u4);
        if (find_sp(fw | (1ULL << blk), fb, 0, prefer_use, nl, out_ps)) { out_w = blk; return true; }
        return false;
    }
    pair<int,int> cs[64]; int nc=0;
    for (int c=0;c<CELLS;c++) if (!((occ>>c)&1ULL)) {
        int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw)&&(L&(1ULL<<c))) s += 1 + 12*__builtin_popcountll(L&fb);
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
    vector<pair<int, vector<pair<int,int>>>> covers; // (d, ps)
    vector<tuple<int, int, unique_ptr<Node>>> reps;  // (b, vid, sub)
};

// Build a compact ValidCover set-cover at (fw2, fb) over ALL legal Black replies b!
// Returns total checkLeaf calls inside `covers`!
void build_covers(uint64_t fw2, uint64_t fb, vector<pair<int, vector<pair<int,int>>>>& covers,
                  vector<int>& b_vid, int nl_fast, int max_rounds, int b_limit_for_rem=999) {
    uint64_t occ2 = fw2 | fb;
    uint64_t uncov = ~occ2; // bitmask of legal b replies not yet covered
    b_vid.assign(64, -1);

    // Check urgent 4-in-a-row Black threat at (fw2, fb) — if exists, only that d is valid!
    uint64_t u4 = 0;
    for (uint64_t L : ALL_LINES) if (!(L & fw2) && __builtin_popcountll(L & fb) >= 4) u4 |= (L & ~occ2);
    if (__builtin_popcountll(u4) > 1) return; // immediate loss if unblocked, shouldn't happen

    // Pre-rank top d candidates at (fw2, fb)
    vector<int> ds;
    if (u4) {
        ds.push_back(__builtin_ctzll(u4));
    } else {
        pair<int,int> cs[64]; int nc=0;
        for (int c=0;c<CELLS;c++) if (!((occ2>>c)&1ULL)) {
            int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw2)&&(L&(1ULL<<c))) s += 1 + 12*__builtin_popcountll(L&fb);
            cs[nc++]={s,c};
        }
        sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
        for (int k=0;k<min(nc, 16);k++) ds.push_back(cs[k].second);
    }

    // Track already-covered cells as `prefer_use` so subsequent pairings pack into them!
    uint64_t covered = 0;
    // Try initial pass with NO hard forbid (prefer_use = 0)
    // Then subsequent passes forbid subsets of `uncov` (or pack into `covered`)!
    for (int round = 0; round < max_rounds && uncov != 0; round++) {
        int n_uncov = __builtin_popcountll(uncov);
        if (n_uncov <= 3) break; // <=3 left: individual leaves are just as cheap or cheaper!

        int best_hit = 0, best_d = -1;
        vector<pair<int,int>> best_ps;

        // First: try preferring `covered` cells with no hard forbid (fast, always finds if valid!)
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
        // Second: if `n_uncov` is small enough (<= 24), try HARD-forbidding ALL remaining `uncov`!
        // That closes ALL remaining replies in ONE SINGLE ValidCover!!
        if (n_uncov <= 24) {
            bool all_closed = false;
            for (int d : ds) {
                if ((occ2 >> d) & 1ULL) continue;
                if ((uncov >> d) & 1ULL) continue; // d must not be in uncov if closing all in 1 shot
                vector<pair<int,int>> ps;
                if (find_sp(fw2 | (1ULL<<d), fb, uncov, covered, nl_fast * 2, ps)) {
                    best_hit = n_uncov; best_d = d; best_ps = std::move(ps); all_closed = true; break;
                }
            }
            if (!all_closed && best_hit < 3) {
                // Try hard-forbidding HALF of `uncov`!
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
        // Third: for larger `n_uncov`, pick a random/greedy subset of `uncov` to keep free!
        if (round >= 2 && best_hit < 5) {
            uint64_t t = uncov;
            uint64_t forbid = 0; int want = min(n_uncov, 14); int cnt = 0;
            // Choose `want` cells from `uncov` that are NOT already in last cover's free?
            // Just take alternating blocks by round!
            int skip = (round - 2) * 3;
            int idx = 0;
            while (t && cnt < want) {
                int b = __builtin_ctzll(t); t &= t - 1;
                if (idx >= skip) { forbid |= 1ULL << b; cnt++; }
                idx++;
            }
            for (int d : ds) {
                if ((occ2 >> d) & 1ULL) continue;
                if ((forbid >> d) & 1ULL) continue;
                vector<pair<int,int>> ps;
                if (find_sp(fw2 | (1ULL<<d), fb, forbid, covered, nl_fast, ps)) {
                    uint64_t free_b = uncov & ~(pair_mask(ps) | (1ULL<<d));
                    int hit = __builtin_popcountll(free_b);
                    if (hit > best_hit) { best_hit = hit; best_d = d; best_ps = std::move(ps); }
                    if (hit >= want) break;
                }
            }
        }
        if (best_d < 0 || best_hit < 2) break; // stop if not gaining >=2 replies per checkLeaf!
        int vid = (int)covers.size();
        uint64_t free_b = uncov & ~(pair_mask(best_ps) | (1ULL<<best_d));
        covers.push_back({best_d, std::move(best_ps)});
        uint64_t t = free_b;
        while (t) { int b = __builtin_ctzll(t); t &= t - 1; b_vid[b] = vid; }
        uncov &= ~free_b;
        covered |= free_b;
    }
    (void)b_limit_for_rem;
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
        // Build covers ONLY when rem_d == 2 (where most replies are immediate P-leaves)!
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

uint64_t canon_diag(uint64_t m) { uint64_t r=0; while(m){int i=__builtin_ctzll(m);m&=m-1;r|=1ULL<<((i%8)*8+(i/8));} return r; }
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

int main(int argc, char** argv) {
    init_lines();
    int r0 = (argc>=2) ? atoi(argv[1]) : 0, c0 = (argc>=3) ? atoi(argv[2]) : 0;
    int save_flag = (argc>=4) ? atoi(argv[3]) : 1;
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
    printf("=== 8x8 VALID-COVER CERT GEN: 1.B(%d,%d) | r2=%zu (diag=%d) ===\n", r0, c0, vec.size(), (int)diag_sym);
    fflush(stdout);

    const int PREF[] = {4*8+5, 5*8+4, 3*8+4, 4*8+3, 2*8+5, 5*8+2, 3*8+5, 5*8+3, 2*8+4, 4*8+2, 1*8+4, 4*8+1, 2*8+3, 3*8+2, 4*8+6, 6*8+4, 3*8+6, 6*8+3, 1*8+3, 3*8+1, 2*8+2, 5*8+5, 4*8+4};
    vector<unique_ptr<Node>> results(vec.size());
    atomic<size_t> idx{0}, done{0}, ok_cnt{0}, fail_cnt{0}, tot_checks{0}, tot_raw{0};
    mutex fmtx; vector<size_t> failed_idx;

    vector<thread> ts;
    for(int t=0;t<16;t++) ts.emplace_back([&](){
        while(true){
            size_t i=idx.fetch_add(1); if(i>=vec.size()) break;
            auto [fw2,fb2]=vec[i]; uint64_t occ=fw2|fb2;
            // Pick best w3 minimizing failing b3 replies (using fast nl=4000)!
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
            // If bf > 0, check remaining cells only if bf > 3 (fast!)
            if (bf > 3) {
                for (int w3=0; w3<CELLS; w3++) {
                    if ((occ>>w3)&1ULL) continue;
                    bool seen=false; for(int p:PREF) if(p==w3){seen=true;break;} if(seen) continue;
                    uint64_t fw3=fw2|(1ULL<<w3), o3=fw3|fb2;
                    int nf=0; vector<pair<int,int>> tmp;
                    for(int b=0;b<CELLS;b++) if(!((o3>>b)&1ULL)){
                        int w4; if(!find_w_sp(fw3, fb2|(1ULL<<b), 16, 1500, w4, tmp)){ if(++nf>=bf) break; }
                    }
                    if(nf<bf){ bf=nf; bw=w3; if(bf==0) break; }
                }
            }

            uint64_t fw3=fw2|(1ULL<<bw), o3=fw3|fb2;
            vector<pair<int, vector<pair<int,int>>>> covers;
            vector<int> b_vid(64, -1);
            build_covers(fw3, fb2, covers, b_vid, 3000, 10);

            auto root = make_unique<Node>(); root->kind = 1; root->w = bw;
            uint64_t cc = covers.size(), rl = 0;
            bool ok = true;
            for(int b=0;b<CELLS;b++) if(!((o3>>b)&1ULL)){
                if (b_vid[b] >= 0) {
                    root->reps.emplace_back(b, b_vid[b], nullptr);
                    rl++;
                    continue;
                }
                uint64_t fb3=fb2|(1ULL<<b), nodes=0;
                unique_ptr<Node> sub;
                int w4; vector<pair<int,int>> ps;
                if(find_w_sp(fw3, fb3, 64, 80000, w4, ps)){
                    sub = make_unique<Node>(); sub->kind=0; sub->w=w4; sub->pairs=std::move(ps);
                    cc++; rl++;
                } else {
                    sub = solve_rec(fw3, fb3, 2, nodes, 20000, cc, rl);
                    if(!sub){ nodes=0; sub = solve_rec(fw3, fb3, 3, nodes, 200000, cc, rl); }
                    if(!sub){ nodes=0; sub = solve_rec(fw3, fb3, 4, nodes, 800000, cc, rl); }
                    if(!sub){ nodes=0; sub = solve_rec(fw3, fb3, 5, nodes, 2500000, cc, rl); }
                }
                if(!sub){ ok=false; break; }
                root->reps.emplace_back(b, -1, std::move(sub));
            }
            if(ok){
                root->covers = std::move(covers);
                tot_checks += cc; tot_raw += rl;
                results[i] = std::move(root);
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

    // PASS 2: retry any failed r2 states by trying ALL 64 w3 candidates with deep fallback!
    if (!failed_idx.empty()) {
        printf("  >>> PASS 2: retrying %zu failed states over ALL w3 (deep fallback!) <<<\n", failed_idx.size());
        fflush(stdout);
        vector<size_t> still_fail;
        for (size_t i : failed_idx) {
            auto [fw2, fb2] = vec[i]; uint64_t occ = fw2 | fb2;
            // Rank all legal w3 by fewest failing b3
            vector<pair<int,int>> wc;
            for (int w3=0; w3<CELLS; w3++) if (!((occ>>w3)&1ULL)) {
                uint64_t fw3=fw2|(1ULL<<w3), o3=fw3|fb2;
                int nf=0; vector<pair<int,int>> tmp;
                for(int b=0;b<CELLS;b++) if(!((o3>>b)&1ULL)){
                    int w4; if(!find_w_sp(fw3, fb2|(1ULL<<b), 32, 4000, w4, tmp)) nf++;
                }
                wc.push_back({nf, w3});
            }
            sort(wc.begin(), wc.end());
            bool solved = false;
            for (int k=0; k<min((int)wc.size(), 12) && !solved; k++) {
                int bw = wc[k].second;
                uint64_t fw3 = fw2 | (1ULL<<bw), o3 = fw3 | fb2;
                auto root = make_unique<Node>(); root->kind = 1; root->w = bw;
                uint64_t cc = 0, rl = 0; bool ok = true;
                for (int b=0; b<CELLS; b++) if (!((o3>>b)&1ULL)) {
                    uint64_t fb3 = fb2 | (1ULL<<b), nodes = 0;
                    unique_ptr<Node> sub; int w4; vector<pair<int,int>> ps;
                    if (find_w_sp(fw3, fb3, 64, 150000, w4, ps)) {
                        sub = make_unique<Node>(); sub->kind=0; sub->w=w4; sub->pairs=std::move(ps);
                        cc++; rl++;
                    } else {
                        sub = solve_rec(fw3, fb3, 2, nodes, 30000, cc, rl);
                        if(!sub){ nodes=0; sub = solve_rec(fw3, fb3, 3, nodes, 300000, cc, rl); }
                        if(!sub){ nodes=0; sub = solve_rec(fw3, fb3, 4, nodes, 1500000, cc, rl); }
                        if(!sub){ nodes=0; sub = solve_rec(fw3, fb3, 5, nodes, 4000000, cc, rl); }
                        if(!sub){ nodes=0; sub = solve_rec(fw3, fb3, 6, nodes, 8000000, cc, rl); }
                    }
                    if(!sub){ ok=false; break; }
                    root->reps.emplace_back(b, -1, std::move(sub));
                }
                if (ok) {
                    tot_checks += cc; tot_raw += rl;
                    results[i] = std::move(root);
                    ok_cnt++; fail_cnt--; solved = true;
                    printf("    PASS 2 SOLVED state %zu (fw=%llu fb=%llu) via w3=%d (nf=%d)!\n",
                           i, (unsigned long long)fw2, (unsigned long long)fb2, bw, wc[k].first);
                    fflush(stdout);
                }
            }
            if (!solved) {
                still_fail.push_back(i);
                printf("    STILL FAIL state %zu (fw=%llu fb=%llu)!\n",
                       i, (unsigned long long)fw2, (unsigned long long)fb2);
                fflush(stdout);
            }
        }
    }
    double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    printf("=== RESULT 1.B(%d,%d) in %.1fs: %zu/%zu OK (FAIL=%zu) | checkLeaf=%llu raw=%llu (%.2fx!) ===\n",
           r0, c0, dt, ok_cnt.load(), vec.size(), fail_cnt.load(),
           (unsigned long long)tot_checks.load(), (unsigned long long)tot_raw.load(),
           (double)tot_raw.load() / max(1.0, (double)tot_checks.load()));
    if(save_flag && fail_cnt.load() == 0){
        char path[256]; snprintf(path, sizeof(path), "/Users/hkk/code/toys/wuziqi/solver9/vc8_%d%d.txt", r0, c0);
        FILE* f = fopen(path, "w");
        fprintf(f, "%d %d %d %zu\n", r0, c0, w1, vec.size());
        for(size_t i=0;i<vec.size();i++){
            fprintf(f, "STATE %llu %llu\n", (unsigned long long)vec[i].first, (unsigned long long)vec[i].second);
            write_node(f, results[i].get());
        }
        fclose(f);
        printf("  SAVED COVER CERT: %s\n", path);
    }
    return 0;
}