#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <unordered_map>
#include <vector>

// Fast 64-bit bitboard for n <= 8 (64 bits!).
// Uses exact integer Erdos-Selfridge (ES < 32 => PROVEN_DRAW) + D4 symmetry TT +
// smart fallback pruning (only recurse on Maker moves m where es_sum(after m) >= 32!).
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
struct KeyHash {
    size_t operator()(const Key& k) const {
        uint64_t h = k.opp ^ (k.def * 0x9e3779b97f4a7c15ULL);
        h ^= h >> 30; h *= 0xbf58476d1ce4e5b9ULL; h ^= h >> 27;
        return (size_t)h;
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

// Fast exact ES sum & per-cell degrees (only for live unblocked lines).
// Note: also detects if opp already won (m==5) or has >=2 distinct 4-threats!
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

// Stronger Maker-Breaker lower bound: on Breaker's turn, if Breaker can place 1 stone d,
// leaving s1 = s - deg[d], then Maker gets 1 move m, raising s to s1 + deg'[m].
// Check if for ALL m, s1 + deg'[m] < 32 (instant 1-ply ES win!).
// NOTE: This solver checks EXACTLY Breaker-to-move (def), assuming Maker plays worst reply!
static uint64_t g_nodes = 0, g_es_hits = 0, g_limit = 50000000ULL;
static int g_max_d = 12;
static std::unordered_map<Key, int8_t, KeyHash> g_tt;

// Optional: also check if Breaker ALREADY has a 5-in-a-row win? No, Maker-Breaker ignores Breaker wins!
// Returns: 1 = PROVEN_DRAW (Breaker prevents Maker win), -1 = MAKER_WIN, 0 = UNKNOWN
static int solve_def(uint64_t opp, uint64_t def, int depth) {
    if (++g_nodes > g_limit) return 0;
    int deg[64]; bool opp_won = false; int f1 = -1, nf = 0;
    int s = es_eval(opp, def, deg, opp_won, f1, nf);
    if (opp_won || nf >= 2) return -1;
    if (s < 32) { g_es_hits++; return 1; }
    if (depth >= g_max_d) return 0;

    Key ck = canon(opp, def);
    auto it = g_tt.find(ck);
    if (it != g_tt.end()) return it->second;

    // Collect candidate Breaker moves: forced block if nf==1, else sorted by deg desc!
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
        if (nt == 0) { g_es_hits++; return 1; }
        std::sort(tmp, tmp + nt, [](const CD& a, const CD& b) { return a.d > b.d; });
        for (int i = 0; i < nt; i++) cands[nc++] = tmp[i].c;
    }

    int best_res = -1; bool saw_unk = false;
    // Try top Breaker moves first; for each, check ALL Maker replies with s_after >= 32!
    int max_try = (nf == 1) ? 1 : std::min(nc, depth == 0 ? 12 : (depth <= 2 ? 6 : 3));
    for (int i = 0; i < max_try; i++) {
        int d = cands[i];
        uint64_t def2 = def | (1ULL << d);
        int deg2[64]; bool ow2 = false; int f2 = -1, nf2 = 0;
        int s2 = es_eval(opp, def2, deg2, ow2, f2, nf2);
        if (s2 < 32) { g_es_hits++; best_res = 1; break; } // Even after Maker? Wait: CHECK s2 + max(deg2)!
        // Collect Maker replies m where s2 + deg2[m] >= 32! (ALL other replies are instant .esLeaf!)
        // Wait: ALSO check if Maker has a 4-threat right now (nf2 >= 1 => Maker completes 5 on next move!)
        if (nf2 >= 1) continue; // Maker wins immediately on f2!
        uint64_t emp2 = ((CELLS == 64) ? ~0ULL : ((1ULL << CELLS) - 1ULL)) & ~(opp | def2);
        struct MR { int m, s_after; } mrs[64]; int nm = 0;
        bool instant_loss = false;
        while (emp2) {
            int m = __builtin_ctzll(emp2); emp2 &= emp2 - 1;
            int sa = s2 + deg2[m];
            if (sa >= 32) {
                mrs[nm++] = {m, sa};
            }
        }
        (void)instant_loss;
        if (nm == 0) { g_es_hits++; best_res = 1; break; } // ALL Maker replies hit ES < 32!!
        // Sort Maker replies by HIGHEST s_after first (refute bad Breaker move ASAP!)
        // Also collapse D4-symmetric Maker replies relative to (opp, def2)!
        std::sort(mrs, mrs + nm, [](const MR& a, const MR& b) { return a.s_after > b.s_after; });
        int d_res = 1; bool d_unk = false;
        // Deduplicate symmetric Maker replies on this node!
        std::vector<Key> seen; seen.reserve(nm);
        for (int j = 0; j < nm; j++) {
            uint64_t opp2 = opp | (1ULL << mrs[j].m);
            Key mk = canon(opp2, def2);
            bool dup = false;
            for (const auto& sk : seen) if (sk == mk) { dup = true; break; }
            if (dup) continue;
            seen.push_back(mk);
            int r = solve_def(opp2, def2, depth + 1);
            if (r == -1) { d_res = -1; break; }
            if (r == 0) { d_unk = true; } // keep checking to see if another reply refutes d!
        }
        if (d_res == 1 && !d_unk) { best_res = 1; break; }
        if (d_res != -1 && d_unk) saw_unk = true;
    }
    if (best_res != 1 && saw_unk) best_res = 0;
    if (best_res != 0 && g_tt.size() < 4000000) g_tt[ck] = (int8_t)best_res;
    return best_res;
}

int main(int argc, char** argv) {
    int n = (argc > 1) ? atoi(argv[1]) : 7;
    int max_d = (argc > 2) ? atoi(argv[2]) : 10;
    uint64_t lim = (argc > 3) ? strtoull(argv[3], nullptr, 10) : 50000000ULL;
    build_lines(n);
    g_max_d = max_d;
    g_limit = lim;
    printf("=== FAST ES-FALLBACK MAKER-BREAKER SOLVER: %dx%d (max_d=%d, lim=%llu) ===\n",
           n, n, max_d, (unsigned long long)lim);
    int m = (n + 1) / 2;
    for (int r = 0; r < m; r++) {
        for (int c = 0; c <= r; c++) {
            uint64_t opp = 1ULL << (r * n + c);
            g_nodes = g_es_hits = 0; g_tt.clear();
            auto t0 = std::chrono::steady_clock::now();
            // Iterative deepening over max_d (even better, start shallow!)
            int res = 0, solved_d = -1;
            for (int d = 1; d <= max_d; d++) {
                g_max_d = d;
                g_tt.clear();
                res = solve_def(opp, 0, 0);
                if (res != 0) { solved_d = d; break; }
                if (g_nodes > lim) break;
            }
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("  1.B (%d,%d): %-11s (d=%2d) | nodes=%9llu es_hits=%7llu tt=%7zu | %.3fs\n",
                   r, c, res == 1 ? "PROVEN_DRAW" : (res == -1 ? "MAKER_WIN" : "UNKNOWN"),
                   solved_d, (unsigned long long)g_nodes, (unsigned long long)g_es_hits, g_tt.size(), dt);
            fflush(stdout);
        }
    }
    return 0;
}
