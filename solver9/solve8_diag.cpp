#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <thread>
#include <unordered_map>
#include <vector>
using namespace std;

static const int N = 8, NL = 96;
static uint64_t L_MASK[NL];
static uint8_t L_DIR[NL];
static int C_LINES[64][20], C_NLINES[64];

static void build_lines() {
    memset(C_NLINES, 0, sizeof(C_NLINES));
    int nl = 0;
    const int dr[4] = {0, 1, 1, 1};
    const int dc[4] = {1, 0, 1, -1};
    for (int r = 0; r < N; r++)
        for (int c = 0; c < N; c++)
            for (int d = 0; d < 4; d++) {
                int er = r + 4 * dr[d], ec = c + 4 * dc[d];
                if (er < 0 || er >= N || ec < 0 || ec >= N) continue;
                uint64_t m = 0;
                for (int k = 0; k < 5; k++) {
                    int idx = (r + k * dr[d]) * N + (c + k * dc[d]);
                    m |= 1ULL << idx;
                    C_LINES[idx][C_NLINES[idx]++] = nl;
                }
                L_DIR[nl] = (uint8_t)d;
                L_MASK[nl++] = m;
            }
    if (nl != NL) { fprintf(stderr, "nl=%d != %d\n", nl, NL); exit(1); }
}

static inline uint64_t sym_bb(uint64_t b, int s) {
    uint64_t r = 0;
    while (b) {
        int i = __builtin_ctzll(b); b &= b - 1;
        int y = i >> 3, x = i & 7, ny, nx;
        switch (s) {
            case 0: ny=y; nx=x; break; case 1: ny=x; nx=7-y; break;
            case 2: ny=7-y; nx=7-x; break; case 3: ny=7-x; nx=y; break;
            case 4: ny=y; nx=7-x; break; case 5: ny=7-y; nx=x; break;
            case 6: ny=x; nx=y; break; case 7: ny=7-x; nx=7-y; break;
        }
        r |= 1ULL << ((ny << 3) | nx);
    }
    return r;
}

struct Key {
    uint64_t opp, def;
    bool operator==(const Key& o) const { return opp == o.opp && def == o.def; }
};
struct KeyHash {
    size_t operator()(const Key& k) const {
        uint64_t h = k.opp * 0x9e3779b97f4a7c15ULL ^ (k.def * 0xbf58476d1ce4e5b9ULL);
        return h ^ (h >> 32);
    }
};
static inline Key canon(uint64_t opp, uint64_t def) {
    Key best = {opp, def};
    for (int s = 1; s < 8; s++) {
        uint64_t o2 = sym_bb(opp, s), d2 = sym_bb(def, s);
        if (o2 < best.opp || (o2 == best.opp && d2 < best.def)) best = {o2, d2};
    }
    return best;
}

static inline int es_eval(uint64_t opp, uint64_t def, int deg[64], bool& opp_won, int& f1, int& nf) {
    memset(deg, 0, sizeof(int) * 64);
    opp_won = false; f1 = -1; nf = 0;
    int s = 0;
    for (int i = 0; i < NL; i++) {
        if (L_MASK[i] & def) continue;
        uint64_t hits = L_MASK[i] & opp;
        int m = __builtin_popcountll(hits);
        if (m == 5) { opp_won = true; return 10000; }
        if (m == 4) {
            int emp = __builtin_ctzll(L_MASK[i] & ~opp);
            if (f1 == -1) { f1 = emp; nf = 1; }
            else if (f1 != emp) nf = 2;
        }
        int w = 1 << m;
        s += w;
        uint64_t rem = L_MASK[i] & ~opp;
        while (rem) {
            int c = __builtin_ctzll(rem); rem &= rem - 1;
            deg[c] += w;
        }
    }
    return s;
}

static uint64_t live3_block_mask(uint64_t opp, uint64_t def) {
    uint64_t occ = opp | def, danger = 0;
    int nd = 0;
    for (int i = 0; i < NL; i++) {
        if (L_MASK[i] & def) continue;
        if (__builtin_popcountll(L_MASK[i] & opp) == 3) {
            uint64_t rem = L_MASK[i] & ~opp, t = rem;
            while (t) {
                int c = __builtin_ctzll(t); t &= t - 1;
                uint64_t o2 = opp | (1ULL << c), win_sq = 0;
                for (int k = 0; k < C_NLINES[c]; k++) {
                    int li = C_LINES[c][k];
                    if (L_DIR[li] != L_DIR[i] || (L_MASK[li] & def)) continue;
                    if (__builtin_popcountll(L_MASK[li] & o2) == 4) win_sq |= (L_MASK[li] & ~o2);
                }
                if (__builtin_popcountll(win_sq) >= 2) {
                    uint64_t bm = rem | win_sq;
                    if (nd == 0) danger = bm; else danger &= bm;
                    nd++;
                }
            }
        }
    }
    return (nd > 0) ? (danger & ~occ) : 0ULL;
}

static bool find_static_pairing(uint64_t opp, uint64_t def, int node_lim) {
    uint64_t live_mask[NL]; int nl = 0;
    for (int i = 0; i < NL; i++) {
        if (L_MASK[i] & def) continue;
        uint64_t rem = L_MASK[i] & ~opp;
        if (__builtin_popcountll(rem) < 2) return false;
        live_mask[nl++] = rem;
    }
    if (nl == 0) return true;
    uint64_t cl_lo[64] = {0}, cl_hi[64] = {0};
    for (int i = 0; i < nl; i++) {
        uint64_t r = live_mask[i];
        while (r) {
            int c = __builtin_ctzll(r); r &= r - 1;
            if (i < 64) cl_lo[c] |= 1ULL << i; else cl_hi[c] |= 1ULL << (i - 64);
        }
    }
    uint64_t all_lo = (nl >= 64) ? ~0ULL : ((1ULL << nl) - 1ULL);
    uint64_t all_hi = (nl <= 64) ? 0ULL : ((1ULL << (nl - 64)) - 1ULL);
    uint64_t avail = ~(opp | def);
    int nodes = 0;
    auto dfs = [&](auto& self, uint64_t ulo, uint64_t uhi, uint64_t av) -> bool {
        if ((ulo | uhi) == 0) return true;
        if (++nodes > node_lim) return false;
        int best_n = 100; uint64_t best_m = 0;
        uint64_t t = ulo;
        while (t) {
            int i = __builtin_ctzll(t); t &= t - 1;
            uint64_t rem = live_mask[i] & av;
            int cnt = __builtin_popcountll(rem);
            if (cnt < 2) return false;
            if (cnt < best_n) { best_n = cnt; best_m = rem; if (cnt == 2) break; }
        }
        if (best_n > 2) {
            t = uhi;
            while (t) {
                int i = 64 + __builtin_ctzll(t); t &= t - 1;
                uint64_t rem = live_mask[i] & av;
                int cnt = __builtin_popcountll(rem);
                if (cnt < 2) return false;
                if (cnt < best_n) { best_n = cnt; best_m = rem; if (cnt == 2) break; }
            }
        }
        int ac[5], na = 0;
        while (best_m) { ac[na++] = __builtin_ctzll(best_m); best_m &= best_m - 1; }
        struct Opt { int u, v; uint64_t hlo, hhi; int cnt; } opts[10]; int no = 0;
        for (int i = 0; i < na; i++)
            for (int j = i + 1; j < na; j++) {
                int u = ac[i], v = ac[j];
                uint64_t hlo = cl_lo[u] & cl_lo[v] & ulo;
                uint64_t hhi = cl_hi[u] & cl_hi[v] & uhi;
                opts[no++] = {u, v, hlo, hhi, __builtin_popcountll(hlo) + __builtin_popcountll(hhi)};
            }
        sort(opts, opts + no, [](const Opt& a, const Opt& b) { return a.cnt > b.cnt; });
        for (int k = 0; k < no; k++) {
            uint64_t bit = (1ULL << opts[k].u) | (1ULL << opts[k].v);
            if (self(self, ulo & ~opts[k].hlo, uhi & ~opts[k].hhi, av & ~bit)) return true;
            if (nodes > node_lim) return false;
        }
        return false;
    };
    return dfs(dfs, all_lo, all_hi, avail);
}

struct SolverCtx {
    int pair_lim, max_width;
    uint64_t nodes = 0, pair_hits = 0, es_hits = 0;
    unordered_map<Key, int8_t, KeyHash> tt;
    chrono::steady_clock::time_point deadline;
    bool timed_out = false;

    int solve_def(uint64_t opp, uint64_t def, int def_left) {
        if ((++nodes & 1023) == 0 && chrono::steady_clock::now() >= deadline) {
            timed_out = true; return 0;
        }
        int deg[64]; bool ow = false; int f1 = -1, nf = 0;
        int s = es_eval(opp, def, deg, ow, f1, nf);
        if (ow || nf >= 2) return -1;
        if (s < 32) { es_hits++; return 1; }
        int plim = (def_left <= 1) ? pair_lim : (def_left == 2 ? 300 : 50);
        if (find_static_pairing(opp, def, plim)) { pair_hits++; return 1; }
        if (def_left <= 0) return 0;

        Key ck = canon(opp, def);
        auto it = tt.find(ck);
        if (it != tt.end()) {
            if (it->second == 1) return 1;
            if (-it->second >= def_left) return -1;
        }

        int cands[64], nc = 0;
        if (nf == 1) {
            cands[nc++] = f1;
        } else {
            uint64_t l3 = live3_block_mask(opp, def);
            uint64_t emp = ~(opp | def);
            struct CD { int c, d; } tmp[64]; int nt = 0;
            while (emp) {
                int c = __builtin_ctzll(emp); emp &= emp - 1;
                if (deg[c] > 0) tmp[nt++] = {c, deg[c] + (((l3 >> c) & 1ULL) ? 10000 : 0)};
            }
            if (nt == 0) return 1;
            sort(tmp, tmp + nt, [](const CD& a, const CD& b) { return a.d > b.d; });
            for (int i = 0; i < nt; i++) cands[nc++] = tmp[i].c;
        }

        int try_n = (nf == 1) ? 1 : min(nc, def_left >= 4 ? 2 : (def_left >= 2 ? max_width : 6));
        vector<Key> bseen;
        for (int i = 0; i < try_n; i++) {
            int d = cands[i];
            uint64_t def2 = def | (1ULL << d);
            Key bk = canon(opp, def2);
            bool dup = false;
            for (auto& sk : bseen) if (sk == bk) { dup = true; break; }
            if (dup) continue;
            bseen.push_back(bk);

            if (find_static_pairing(opp, def2, (def_left <= 2 ? pair_lim : 500))) { pair_hits++; tt[ck] = 1; return 1; }
            if (def_left == 1) continue;

            int deg2[64]; bool ow2 = false; int f2 = -1, nf2 = 0;
            int s2 = es_eval(opp, def2, deg2, ow2, f2, nf2);
            if (nf2 >= 1) continue;
            if (s2 < 32) { es_hits++; tt[ck] = 1; return 1; }

            uint64_t emp2 = ~(opp | def2);
            struct MR { int m, sa; } mrs[64]; int nm = 0;
            while (emp2) {
                int m = __builtin_ctzll(emp2); emp2 &= emp2 - 1;
                if (s2 + deg2[m] >= 32) mrs[nm++] = {m, s2 + deg2[m]};
            }
            if (nm == 0) { es_hits++; tt[ck] = 1; return 1; }
            sort(mrs, mrs + nm, [](const MR& a, const MR& b) { return a.sa > b.sa; });
            vector<Key> mseen;
            bool ok = true;
            for (int j = 0; j < nm; j++) {
                uint64_t opp2 = opp | (1ULL << mrs[j].m);
                Key mk = canon(opp2, def2);
                bool md = false;
                for (auto& sk : mseen) if (sk == mk) { md = true; break; }
                if (md) continue;
                mseen.push_back(mk);
                int r = solve_def(opp2, def2, def_left - 1);
                if (timed_out) return 0;
                if (r != 1) { ok = false; break; }
            }
            if (ok) { tt[ck] = 1; return 1; }
        }
        if (!timed_out && tt.size() < 2000000) tt[ck] = (int8_t)(-def_left);
        return 0;
    }
};

bool solve_8x8_w(int r0, int c0, int def_moves, int pair_lim, int max_width, double secs_per_d) {
    uint64_t opp = 1ULL << (r0 * N + c0);
    int deg[64]; bool ow = false; int f1 = -1, nf = 0;
    es_eval(opp, 0, deg, ow, f1, nf);
    struct CD { int c, d; };
    vector<CD> dcands;
    for (int i = 0; i < 64; i++) if (!((opp >> i) & 1ULL) && deg[i] > 0) dcands.push_back({i, deg[i]});
    sort(dcands.begin(), dcands.end(), [](const CD& a, const CD& b) { return a.d > b.d; });

    vector<Key> dseen;
    int tried = 0;
    for (auto& cd : dcands) {
        if (tried >= 2) break;
        int d = cd.c;
        uint64_t def2 = 1ULL << d;
        Key dk = canon(opp, def2);
        bool dup = false;
        for (auto& sk : dseen) if (sk == dk) { dup = true; break; }
        if (dup) continue;
        dseen.push_back(dk);
        tried++;

        vector<uint64_t> replies; vector<Key> rseen;
        uint64_t emp2 = ~(opp | def2);
        int deg2[64]; bool ow2 = false; int f2 = -1, nf2 = 0;
        int s2 = es_eval(opp, def2, deg2, ow2, f2, nf2);
        struct MR { int m, sa; }; vector<MR> mrs;
        while (emp2) {
            int m = __builtin_ctzll(emp2); emp2 &= emp2 - 1;
            if (s2 + deg2[m] >= 32) mrs.push_back({m, s2 + deg2[m]});
        }
        sort(mrs.begin(), mrs.end(), [](const MR& a, const MR& b) { return a.sa > b.sa; });
        for (auto& mr : mrs) {
            uint64_t o2 = opp | (1ULL << mr.m);
            Key mk = canon(o2, def2);
            bool md = false;
            for (auto& sk : rseen) if (sk == mk) { md = true; break; }
            if (!md) { rseen.push_back(mk); replies.push_back(o2); }
        }

        auto t0 = chrono::steady_clock::now();
        auto deadline = t0 + chrono::milliseconds((int)(secs_per_d * 1000));
        atomic<size_t> next_i{0};
        atomic<int> proven{0}, failed{0}, timeouts{0};
        atomic<uint64_t> tot_nodes{0}, tot_pair{0};

        auto worker = [&]() {
            SolverCtx ctx; ctx.pair_lim = pair_lim; ctx.max_width = max_width; ctx.deadline = deadline;
            while (true) {
                size_t i = next_i.fetch_add(1);
                if (i >= replies.size()) break;
                if (chrono::steady_clock::now() >= deadline) { timeouts++; continue; }
                ctx.timed_out = false;
                int r = ctx.solve_def(replies[i], def2, def_moves - 1);
                if (r == 1) proven++; else if (ctx.timed_out) timeouts++; else failed++;
            }
            tot_nodes += ctx.nodes; tot_pair += ctx.pair_hits;
        };
        vector<thread> ts;
        for (int t = 0; t < 16; t++) ts.emplace_back(worker);
        for (auto& t : ts) t.join();
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("  1.B(%d,%d) 2.W(%d,%d): proven=%d/%zu fail=%d tmo=%d | nodes=%llu pair=%llu | %.2fs\n",
               r0, c0, d / N, d % N, proven.load(), replies.size(), failed.load(), timeouts.load(),
               (unsigned long long)tot_nodes.load(), (unsigned long long)tot_pair.load(), dt);
        fflush(stdout);
        if (proven.load() == (int)replies.size()) return true;
    }
    return false;
}

int main(int argc, char** argv) {
    build_lines();
    int r0 = (argc > 1) ? atoi(argv[1]) : 0;
    int c0 = (argc > 2) ? atoi(argv[2]) : 0;
    int dm = (argc > 3) ? atoi(argv[3]) : 5;
    int pl = (argc > 4) ? atoi(argv[4]) : 25000;
    int mw = (argc > 5) ? atoi(argv[5]) : 3;
    double secs = (argc > 6) ? atof(argv[6]) : 20.0;
    printf("=== 8x8 ¬BlackWin 16-CORE SOLVER: 1.B(%d,%d) dm=%d pl=%d mw=%d secs=%.1f ===\n",
           r0, c0, dm, pl, mw, secs);
    bool ok = solve_8x8_w(r0, c0, dm, pl, mw, secs);
    printf("RESULT 1.B(%d,%d): %s\n", r0, c0, ok ? "*** PROVEN ¬BlackWin!! ***" : "OPEN");
    return 0;
}
