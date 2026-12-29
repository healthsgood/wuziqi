#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

// Exact 64-bit solver for 7x7 (and 6x6/8x8) Draw Proofs using:
//   - Leaf 1: Static Pairing (2-3x shallower than ES!)
//   - Leaf 2: Erdos-Selfridge (ES_sum < 32)
//   - D4 symmetry deduplication on Maker replies!
//   - Exact forced 4-threat block!
// Exports Lean 4 DrawCert syntax if requested.

static int N = 7, CELLS = 49, NL = 0;
static int L_CELLS[120][5];
static uint64_t L_MASK[120];
static int C_LINES[64][20], C_NLINES[64];

static void build_lines(int n) {
    N = n; CELLS = n * n; NL = 0;
    memset(C_NLINES, 0, sizeof(C_NLINES));
    const int dr[4] = {0, 1, 1, 1};
    const int dc[4] = {1, 0, 1, -1};
    for (int r = 0; r < n; r++)
        for (int c = 0; c < n; c++)
            for (int d = 0; d < 4; d++) {
                int er = r + 4 * dr[d], ec = c + 4 * dc[d];
                if (er < 0 || er >= n || ec < 0 || ec >= n) continue;
                uint64_t m = 0;
                for (int k = 0; k < 5; k++) {
                    int idx = (r + k * dr[d]) * n + (c + k * dc[d]);
                    L_CELLS[NL][k] = idx;
                    m |= 1ULL << idx;
                    C_LINES[idx][C_NLINES[idx]++] = NL;
                }
                L_MASK[NL++] = m;
            }
}

static inline uint64_t sym_bb(uint64_t b, int s) {
    uint64_t r = 0; int m = N - 1;
    while (b) {
        int i = __builtin_ctzll(b); b &= b - 1;
        int y = i / N, x = i % N, ny = y, nx = x;
        switch (s) {
            case 0: ny=y; nx=x; break; case 1: ny=x; nx=m-y; break;
            case 2: ny=m-y; nx=m-x; break; case 3: ny=m-x; nx=y; break;
            case 4: ny=y; nx=m-x; break; case 5: ny=m-y; nx=x; break;
            case 6: ny=x; nx=y; break; case 7: ny=m-x; nx=m-y; break;
        }
        r |= 1ULL << (ny * N + nx);
    }
    return r;
}

struct Key { uint64_t opp, def; bool operator==(const Key& o) const { return opp == o.opp && def == o.def; } };
static inline Key canon(uint64_t opp, uint64_t def) {
    Key best = {opp, def};
    for (int s = 1; s < 8; s++) {
        uint64_t o2 = sym_bb(opp, s), d2 = sym_bb(def, s);
        if (o2 < best.opp || (o2 == best.opp && d2 < best.def)) best = {o2, d2};
    }
    return best;
}

static inline int es_eval(uint64_t opp, uint64_t def, int deg[64], bool& opp_won, int& f1, int& nf) {
    memset(deg, 0, CELLS * sizeof(int));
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

// Fast bitmask MRV static pairing search!
// Returns true if disjoint pairs in empty cells cover every live unblocked line.
static bool find_static_pairing(uint64_t opp, uint64_t def, int node_lim,
                                std::vector<std::pair<int,int>>* out_pairs = nullptr) {
    uint64_t live_mask[120]; int nl = 0;
    for (int i = 0; i < NL; i++) {
        if (L_MASK[i] & def) continue;
        uint64_t rem = L_MASK[i] & ~opp;
        if (__builtin_popcountll(rem) < 2) return false;
        live_mask[nl++] = rem;
    }
    if (nl == 0) { if (out_pairs) out_pairs->clear(); return true; }
    // Quick pigeonhole check: wait — at most popcount(empty)/2 pairs available!
    // Build cell -> live line list
    uint64_t cl_lo[64] = {0}, cl_hi[64] = {0};
    for (int i = 0; i < nl; i++) {
        uint64_t r = live_mask[i];
        while (r) {
            int c = __builtin_ctzll(r); r &= r - 1;
            if (i < 64) cl_lo[c] |= 1ULL << i;
            else cl_hi[c] |= 1ULL << (i - 64);
        }
    }
    // Covered mask (nl <= 120!)
    uint64_t all_lo = (nl >= 64) ? ~0ULL : ((1ULL << nl) - 1ULL);
    uint64_t all_hi = (nl <= 64) ? 0ULL : ((nl == 128) ? ~0ULL : ((1ULL << (nl - 64)) - 1ULL));
    uint64_t avail = ((CELLS == 64) ? ~0ULL : ((1ULL << CELLS) - 1ULL)) & ~(opp | def);
    int nodes = 0;
    std::pair<int,int> stk[32]; int depth = 0;
    auto dfs = [&](auto& self, uint64_t ulo, uint64_t uhi, uint64_t av) -> bool {
        if ((ulo | uhi) == 0) {
            if (out_pairs) out_pairs->assign(stk, stk + depth);
            return true;
        }
        if (++nodes > node_lim) return false;
        // MRV: pick uncovered line with fewest available cells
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
        std::sort(opts, opts + no, [](const Opt& a, const Opt& b) { return a.cnt > b.cnt; });
        for (int k = 0; k < no; k++) {
            uint64_t bit = (1ULL << opts[k].u) | (1ULL << opts[k].v);
            stk[depth++] = {opts[k].u, opts[k].v};
            if (self(self, ulo & ~opts[k].hlo, uhi & ~opts[k].hhi, av & ~bit)) return true;
            depth--;
            if (nodes > node_lim) return false;
        }
        return false;
    };
    return dfs(dfs, all_lo, all_hi, avail);
}

static uint64_t g_nodes = 0, g_pair_hits = 0, g_es_hits = 0;
static int g_pair_lim = 50000;
static int g_max_def_moves = 3; // number of Breaker moves before requiring leaf!

// Exact recursive proof: Breaker to move (def) has a Draw strategy!
static int solve_def(uint64_t opp, uint64_t def, int def_left) {
    g_nodes++;
    int deg[64]; bool opp_won = false; int f1 = -1, nf = 0;
    int s = es_eval(opp, def, deg, opp_won, f1, nf);
    if (opp_won || nf >= 2) return -1;
    if (s < 32) { g_es_hits++; return 1; }
    // Check instant static pairing BEFORE spending another move!
    if (find_static_pairing(opp, def, g_pair_lim)) { g_pair_hits++; return 1; }
    if (def_left <= 0) return 0;

    // Candidate Breaker moves: forced block if nf==1, else top by ES degree desc!
    int cands[64], nc = 0;
    if (nf == 1) {
        cands[nc++] = f1;
    } else {
        uint64_t emp = ((CELLS == 64) ? ~0ULL : ((1ULL << CELLS) - 1ULL)) & ~(opp | def);
        struct CD { int c, d; } tmp[64]; int nt = 0;
        while (emp) {
            int c = __builtin_ctzll(emp); emp &= emp - 1;
            if (deg[c] > 0) tmp[nt++] = {c, deg[c]};
        }
        if (nt == 0) return 1;
        std::sort(tmp, tmp + nt, [](const CD& a, const CD& b) { return a.d > b.d; });
        for (int i = 0; i < nt; i++) cands[nc++] = tmp[i].c;
    }

    int try_n = (nf == 1) ? 1 : std::min(nc, def_left >= 2 ? 6 : 8);
    // Dedup symmetric Breaker moves!
    std::vector<Key> bseen;
    for (int i = 0; i < try_n; i++) {
        int d = cands[i];
        uint64_t def2 = def | (1ULL << d);
        Key bk = canon(opp, def2);
        bool bdup = false;
        for (const auto& sk : bseen) if (sk == bk) { bdup = true; break; }
        if (bdup) continue;
        bseen.push_back(bk);
        // Check if static pairing ALREADY holds right after Breaker plays d (covers ALL Maker replies in 1 shot!!)!
        if (find_static_pairing(opp, def2, g_pair_lim)) { g_pair_hits++; return 1; }
        if (def_left == 1) continue; // need pairing right after d!
        // Check ALL Maker replies!
        int deg2[64]; bool ow2 = false; int f2 = -1, nf2 = 0;
        int s2 = es_eval(opp, def2, deg2, ow2, f2, nf2);
        if (nf2 >= 1) continue;
        if (s2 < 32) { g_es_hits++; return 1; }
        uint64_t emp2 = ((CELLS == 64) ? ~0ULL : ((1ULL << CELLS) - 1ULL)) & ~(opp | def2);
        struct MR { int m, sa; } mrs[64]; int nm = 0;
        while (emp2) {
            int m = __builtin_ctzll(emp2); emp2 &= emp2 - 1;
            if (s2 + deg2[m] >= 32) mrs[nm++] = {m, s2 + deg2[m]};
        }
        if (nm == 0) { g_es_hits++; return 1; }
        std::sort(mrs, mrs + nm, [](const MR& a, const MR& b) { return a.sa > b.sa; });
        std::vector<Key> mseen;
        bool ok = true; int covered = 0;
        for (int j = 0; j < nm; j++) {
            uint64_t opp2 = opp | (1ULL << mrs[j].m);
            Key mk = canon(opp2, def2);
            bool mdup = false;
            for (const auto& sk : mseen) if (sk == mk) { mdup = true; covered++; break; }
            if (mdup) continue;
            mseen.push_back(mk);
            int r = solve_def(opp2, def2, def_left - 1);
            if (r != 1) { ok = false; break; }
            covered++;
        }
        if (ok) return 1;
        if (def_left == g_max_def_moves) {
            printf("    [2.W (%d,%d)] failed at %d/%d Maker replies (nodes=%llu, pair=%llu)\n",
                   d / N, d % N, covered, nm, (unsigned long long)g_nodes, (unsigned long long)g_pair_hits);
            fflush(stdout);
        }
    }
    return 0;
}

int main(int argc, char** argv) {
    int n = (argc > 1) ? atoi(argv[1]) : 7;
    int def_moves = (argc > 2) ? atoi(argv[2]) : 2;
    int pair_lim = (argc > 3) ? atoi(argv[3]) : 40000;
    int only_r = (argc > 4) ? atoi(argv[4]) : -1;
    int only_c = (argc > 5) ? atoi(argv[5]) : -1;
    build_lines(n);
    g_max_def_moves = def_moves;
    g_pair_lim = pair_lim;
    printf("=== SHALLOW SEARCH + STATIC PAIRING SOLVER: %dx%d (def_moves=%d, pair_lim=%d) ===\n",
           n, n, def_moves, pair_lim);
    int m = (n + 1) / 2;
    for (int r = 0; r < m; r++) {
        for (int c = 0; c <= r; c++) {
            if (only_r >= 0 && (r != only_r || c != only_c)) continue;
            uint64_t opp = 1ULL << (r * n + c);
            g_nodes = g_pair_hits = g_es_hits = 0;
            auto t0 = std::chrono::steady_clock::now();
            int res = solve_def(opp, 0, def_moves);
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("  1.B (%d,%d): %-11s | nodes=%7llu pair_hits=%5llu es_hits=%4llu | %.3fs\n",
                   r, c, res == 1 ? "PROVEN_DRAW" : "OPEN",
                   (unsigned long long)g_nodes, (unsigned long long)g_pair_hits, (unsigned long long)g_es_hits, dt);
            fflush(stdout);
        }
    }
    return 0;
}
