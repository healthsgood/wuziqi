#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <unordered_map>
#include <vector>

// Exact 2-word bitboard for any n x n board with n <= 11 (121 <= 128 bits!).
struct BB {
    uint64_t lo = 0, hi = 0;
    inline bool has(int i) const { return i < 64 ? ((lo >> i) & 1ULL) : ((hi >> (i - 64)) & 1ULL); }
    inline void set(int i) { if (i < 64) lo |= 1ULL << i; else hi |= 1ULL << (i - 64); }
    inline void clr(int i) { if (i < 64) lo &= ~(1ULL << i); else hi &= ~(1ULL << (i - 64)); }
    inline bool any() const { return (lo | hi) != 0; }
    inline bool overlaps(const BB& o) const { return ((lo & o.lo) | (hi & o.hi)) != 0; }
    inline bool operator==(const BB& o) const { return lo == o.lo && hi == o.hi; }
    inline int pop() const { return __builtin_popcountll(lo) + __builtin_popcountll(hi); }
};

struct Key {
    BB opp, def;
    uint8_t turn; // 0 = def (Breaker) to move, 1 = opp (Maker) to move
    bool operator==(const Key& o) const { return turn == o.turn && opp == o.opp && def == o.def; }
};
struct KeyHash {
    size_t operator()(const Key& k) const {
        uint64_t h = k.opp.lo ^ (k.opp.hi * 0x9e3779b97f4a7c15ULL);
        h ^= (k.def.lo * 0xbf58476d1ce4e5b9ULL) ^ (k.def.hi * 0x94d049bb133111ebULL);
        h ^= (uint64_t)k.turn * 0x517cc1b727220a95ULL;
        h ^= h >> 30; h *= 0xbf58476d1ce4e5b9ULL; h ^= h >> 27;
        return (size_t)h;
    }
};

struct Line { int cells[5]; BB mask; };

static int N = 7, CELLS = 49;
static std::vector<Line> LINES;
static std::vector<std::vector<int>> CELL_LINES;

static void build_lines(int n) {
    N = n; CELLS = n * n;
    LINES.clear();
    CELL_LINES.assign(CELLS, {});
    const int dr[4] = {0, 1, 1, 1};
    const int dc[4] = {1, 0, 1, -1};
    for (int r = 0; r < n; r++) {
        for (int c = 0; c < n; c++) {
            for (int d = 0; d < 4; d++) {
                int er = r + 4 * dr[d], ec = c + 4 * dc[d];
                if (er < 0 || er >= n || ec < 0 || ec >= n) continue;
                Line L; L.mask = {0, 0};
                int id = (int)LINES.size();
                for (int k = 0; k < 5; k++) {
                    int idx = (r + k * dr[d]) * n + (c + k * dc[d]);
                    L.cells[k] = idx;
                    L.mask.set(idx);
                    CELL_LINES[idx].push_back(id);
                }
                LINES.push_back(L);
            }
        }
    }
}

// Exact integer Erdos-Selfridge weight sum (scaled by 2^5 = 32):
// weight(live line with m opp stones) = 2^m.
// Theorem (ES 1973): On Breaker's turn, if no line has m==5 and sum < 32,
// Breaker has a deterministic greedy strategy preventing Maker from EVER completing a 5!
static int es_sum(const BB& opp, const BB& def, int* out_deg = nullptr, bool* opp_won = nullptr, int* imm_win_cell = nullptr) {
    if (out_deg) memset(out_deg, 0, CELLS * sizeof(int));
    if (opp_won) *opp_won = false;
    if (imm_win_cell) *imm_win_cell = -1;
    int sum = 0;
    for (const auto& L : LINES) {
        if (L.mask.overlaps(def)) continue;
        int m = 0, emp = -1;
        for (int k = 0; k < 5; k++) {
            int c = L.cells[k];
            if (opp.has(c)) m++;
            else emp = c;
        }
        if (m == 5) { if (opp_won) *opp_won = true; return 1000000; }
        if (m == 4 && imm_win_cell) *imm_win_cell = emp;
        int w = 1 << m;
        sum += w;
        if (out_deg) {
            for (int k = 0; k < 5; k++) {
                int c = L.cells[k];
                if (!opp.has(c)) out_deg[c] += w;
            }
        }
    }
    return sum;
}

// Check if Maker has a forced win by greedy ES play? No — test greedy ES Breaker against ALL Maker lines!
// Note: ES potential check can be run AFTER Breaker moves AND Maker replies, OR before Breaker moves:
// If Breaker to move and es_sum < 32 => PROVEN_DRAW (Breaker prevents opp win forever)!
// Better yet: also check EXACT 1-move lookahead! If def to move, check if some move gives
// max_maker_deg(opp', def') such that for ALL m, es_sum(opp' U {m}, def') < 32! (Already covered by es_sum < 32!)
// Even stronger: "ES with exact forced blocks": when Maker has a 4-threat (1 empty cell),
// Breaker MUST take it! So if there are >=2 distinct 4-threat empty cells, Maker wins immediately!

// Also include exact static pairing test as an alternative leaf certificate (for smaller remaining subgames)!
static bool check_static_pairing_fast(const BB& opp, const BB& def, int node_lim = 50000) {
    int lc_cnt = 0;
    int lc[160][5], lsz[160];
    int cl[128][24], clsz[128];
    memset(clsz, 0, sizeof(clsz));
    for (const auto& L : LINES) {
        if (L.mask.overlaps(def)) continue;
        int sz = 0;
        for (int k = 0; k < 5; k++) {
            int c = L.cells[k];
            if (!opp.has(c)) {
                lc[lc_cnt][sz++] = c;
                cl[c][clsz[c]++] = lc_cnt;
            }
        }
        if (sz < 2) return false;
        lsz[lc_cnt++] = sz;
    }
    if (lc_cnt == 0) return true;
    uint8_t used[128] = {0}, cov[160] = {0};
    int nodes = 0;
    auto dfs = [&](auto& self, int uncov) -> bool {
        if (uncov == 0) return true;
        if (++nodes > node_lim) return false;
        int best_l = -1, best_n = 100, best_a[5];
        for (int i = 0; i < lc_cnt; i++) {
            if (cov[i]) continue;
            int a[5], na = 0;
            for (int k = 0; k < lsz[i]; k++) if (!used[lc[i][k]]) a[na++] = lc[i][k];
            if (na < 2) return false;
            if (na < best_n) {
                best_n = na; best_l = i;
                for (int k = 0; k < na; k++) best_a[k] = a[k];
                if (na == 2) break;
            }
        }
        if (best_l < 0) return true;
        struct Opt { int u, v, h; } opts[10]; int no = 0;
        for (int i = 0; i < best_n; i++)
            for (int j = i + 1; j < best_n; j++) {
                int u = best_a[i], v = best_a[j], h = 0;
                for (int t = 0; t < clsz[u]; t++) {
                    int lid = cl[u][t]; if (cov[lid]) continue;
                    for (int k = 0; k < lsz[lid]; k++) if (lc[lid][k] == v) { h++; break; }
                }
                opts[no++] = {u, v, h};
            }
        std::sort(opts, opts + no, [](const Opt& a, const Opt& b) { return a.h > b.h; });
        for (int p = 0; p < no; p++) {
            int u = opts[p].u, v = opts[p].v;
            used[u] = used[v] = 1;
            int newly[32], nn = 0;
            for (int t = 0; t < clsz[u]; t++) {
                int lid = cl[u][t]; if (cov[lid]) continue;
                for (int k = 0; k < lsz[lid]; k++) if (lc[lid][k] == v) { cov[lid] = 1; newly[nn++] = lid; break; }
            }
            if (self(self, uncov - nn)) return true;
            for (int i = 0; i < nn; i++) cov[newly[i]] = 0;
            used[u] = used[v] = 0;
        }
        return false;
    };
    return dfs(dfs, lc_cnt);
}

// Fast exact alpha-beta Maker-Breaker prover with:
//   - ES leaf certificate: Breaker to move && es_sum < 32 => PROVEN_DRAW (Breaker prevents opp win!)
//   - Greedy ES move ordering (Breaker picks highest deg, Maker picks highest deg!)
//   - Exact forced-block check (if Maker has 1 four-threat, Breaker must block; >=2 => Maker wins!)
//   - Full D4 symmetry canonicalization at shallow depth (optional)
// Returns: 1 = Breaker PROVABLY prevents Maker win (DRAW!), -1 = Maker wins, 0 = UNKNOWN (depth/node limit)
static uint64_t g_nodes = 0, g_es_leaves = 0, g_pair_leaves = 0;
static uint64_t g_node_limit = 50000000ULL;
static int g_max_depth = 12;
static int g_use_pair = 0;
static std::unordered_map<Key, int8_t, KeyHash> g_tt;

// Canonicalize (opp, def) under D4 to slash tree size by up to 8x!
static Key canon(const BB& opp, const BB& def, uint8_t turn) {
    auto apply_sym = [](const BB& b, int s) -> BB {
        BB r;
        uint64_t lo = b.lo, hi = b.hi;
        while (lo) {
            int i = __builtin_ctzll(lo); lo &= lo - 1;
            int y = i / N, x = i % N, ny = y, nx = x, m = N - 1;
            switch (s) {
                case 0: ny=y; nx=x; break; case 1: ny=x; nx=m-y; break;
                case 2: ny=m-y; nx=m-x; break; case 3: ny=m-x; nx=y; break;
                case 4: ny=y; nx=m-x; break; case 5: ny=m-y; nx=x; break;
                case 6: ny=x; nx=y; break; case 7: ny=m-x; nx=m-y; break;
            }
            r.set(ny * N + nx);
        }
        while (hi) {
            int i = 64 + __builtin_ctzll(hi); hi &= hi - 1;
            int y = i / N, x = i % N, ny = y, nx = x, m = N - 1;
            switch (s) {
                case 0: ny=y; nx=x; break; case 1: ny=x; nx=m-y; break;
                case 2: ny=m-y; nx=m-x; break; case 3: ny=m-x; nx=y; break;
                case 4: ny=y; nx=m-x; break; case 5: ny=m-y; nx=x; break;
                case 6: ny=x; nx=y; break; case 7: ny=m-x; nx=m-y; break;
            }
            r.set(ny * N + nx);
        }
        return r;
    };
    auto lt = [](const BB& a, const BB& b) { return a.hi != b.hi ? a.hi < b.hi : a.lo < b.lo; };
    Key best = {opp, def, turn};
    for (int s = 1; s < 8; s++) {
        BB o2 = apply_sym(opp, s), d2 = apply_sym(def, s);
        if (lt(o2, best.opp) || (o2 == best.opp && lt(d2, best.def))) {
            best = {o2, d2, turn};
        }
    }
    return best;
}

// Compute live forced 4-threats for Maker
static int count_maker_fours(const BB& opp, const BB& def, int* out_cell) {
    int c1 = -1, c2 = -1;
    for (const auto& L : LINES) {
        if (L.mask.overlaps(def)) continue;
        int m = 0, emp = -1;
        for (int k = 0; k < 5; k++) {
            int c = L.cells[k];
            if (opp.has(c)) m++;
            else emp = c;
        }
        if (m == 5) return 99;
        if (m == 4) {
            if (c1 == -1) c1 = emp;
            else if (c1 != emp) { c2 = emp; return 2; }
        }
    }
    if (out_cell) *out_cell = c1;
    return c1 == -1 ? 0 : 1;
}

// Proof-of-draw search: Breaker moves to KEEP es_sum < 32 (or static pairing!).
// Note: this checks Maker-Breaker (White ONLY tries to block Black's 5, ignoring White's own 5s) —
// even STRONGER than Freestyle Draw! If Maker-Breaker Breaker wins, White DEFINITELY cannot lose!
static int prove_no_win(const BB& opp, const BB& def, int turn, int depth) {
    if (++g_nodes > g_node_limit) return 0;
    int deg[128]; bool won = false; int imm = -1;
    int s = es_sum(opp, def, deg, &won, &imm);
    if (won) return -1;
    if (s == 0) { g_es_leaves++; return 1; }
    if (turn == 0 && s < 32) { g_es_leaves++; return 1; } // ERDŐS-SELFRIDGE EXACT DRAW!
    // Check forced 4-threats!
    if (turn == 0) {
        int fc = -1; int nf = count_maker_fours(opp, def, &fc);
        if (nf >= 2) return -1; // Maker has double-4 -> Maker wins!
        if (nf == 1) {
            BB d2 = def; d2.set(fc);
            return prove_no_win(opp, d2, 1, depth + 1);
        }
    } else {
        if (imm != -1) return -1; // Maker completes 5 immediately!
    }
    if (g_use_pair && turn == 0 && s <= 64 && depth >= 2) {
        if (check_static_pairing_fast(opp, def, 4000)) { g_pair_leaves++; return 1; }
    }
    if (depth >= g_max_depth) return 0;
    // TT lookup (with D4 symmetry!)
    Key ck = canon(opp, def, (uint8_t)turn);
    auto it = g_tt.find(ck);
    if (it != g_tt.end()) return it->second;

    // Collect empty cells with deg > 0, sorted by deg descending
    struct Cand { int c, d; } cands[128]; int nc = 0;
    for (int i = 0; i < CELLS; i++) {
        if (!opp.has(i) && !def.has(i) && deg[i] > 0) cands[nc++] = {i, deg[i]};
    }
    if (nc == 0) return 1;
    std::sort(cands, cands + nc, [](const Cand& a, const Cand& b) { return a.d > b.d; });

    int res;
    if (turn == 0) {
        // Breaker OR node: ANY move that proves draw works!
        // Try top moves ordered by ES degree reduction!
        res = -1; bool saw_unk = false;
        // Quick pruning: Breaker only needs to inspect moves that drop ES enough or touch active lines
        for (int i = 0; i < nc; i++) {
            BB d2 = def; d2.set(cands[i].c);
            int r = prove_no_win(opp, d2, 1, depth + 1);
            if (r == 1) { res = 1; break; }
            if (r == 0) saw_unk = true;
        }
        if (res != 1 && saw_unk) res = 0;
    } else {
        // Maker AND node: ALL moves must be defended (even non-threat moves? In Maker-Breaker, passing only helps Breaker!)
        // Exactness: Maker playing a cell with deg==0 only removes an empty square (cannot create a line),
        // AND Breaker can reply arbitrarily! So if Breaker already has a win from (opp, def, 0) it's even easier —
        // to stay 100% EXACT we check all deg>0 moves (strictly dominating deg==0 moves since monotone!).
        res = 1; bool saw_unk = false;
        for (int i = 0; i < nc; i++) {
            BB o2 = opp; o2.set(cands[i].c);
            int r = prove_no_win(o2, def, 0, depth + 1);
            if (r == -1) { res = -1; break; }
            if (r == 0) saw_unk = true;
        }
        if (res == 1 && saw_unk) res = 0;
    }
    if (res != 0 && g_tt.size() < 4000000) g_tt[ck] = (int8_t)res;
    return res;
}

int main(int argc, char** argv) {
    int n = (argc > 1) ? atoi(argv[1]) : 7;
    int max_d = (argc > 2) ? atoi(argv[2]) : 8;
    int use_pair = (argc > 3) ? atoi(argv[3]) : 1;
    uint64_t lim = (argc > 4) ? strtoull(argv[4], nullptr, 10) : 20000000ULL;
    build_lines(n);
    g_max_depth = max_d;
    g_use_pair = use_pair;
    g_node_limit = lim;
    printf("=== MAKER-BREAKER ES+PAIRING PROOF SEARCH: %dx%d (max_d=%d, pair=%d, lim=%llu) ===\n",
           n, n, max_d, use_pair, (unsigned long long)lim);
    int m = (n + 1) / 2;
    for (int r = 0; r < m; r++) {
        for (int c = 0; c <= r; c++) {
            BB opp, def; opp.set(r * n + c);
            g_nodes = g_es_leaves = g_pair_leaves = 0;
            g_tt.clear();
            auto t0 = std::chrono::steady_clock::now();
            int res = prove_no_win(opp, def, 0, 0);
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("  1.B (%d,%d): %-11s | nodes=%9llu es_leaves=%7llu pair_leaves=%5llu | %.3fs\n",
                   r, c, res == 1 ? "PROVEN_DRAW" : (res == -1 ? "MAKER_WIN" : "UNKNOWN"),
                   (unsigned long long)g_nodes, (unsigned long long)g_es_leaves, (unsigned long long)g_pair_leaves, dt);
            fflush(stdout);
        }
    }
    return 0;
}
