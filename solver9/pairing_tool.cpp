#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

struct BB {
    uint64_t lo = 0, hi = 0;
    inline bool has(int i) const { return i < 64 ? ((lo >> i) & 1ULL) : ((hi >> (i - 64)) & 1ULL); }
    inline void set(int i) { if (i < 64) lo |= 1ULL << i; else hi |= 1ULL << (i - 64); }
    inline void clr(int i) { if (i < 64) lo &= ~(1ULL << i); else hi &= ~(1ULL << (i - 64)); }
    inline bool any() const { return (lo | hi) != 0; }
    inline bool operator&(const BB& o) const { return ((lo & o.lo) | (hi & o.hi)) != 0; }
    inline BB operator|(const BB& o) const { return {lo | o.lo, hi | o.hi}; }
    inline BB band(const BB& o) const { return {lo & o.lo, hi & o.hi}; }
    inline BB bnot() const { return {~lo, ~hi}; }
    inline int pop() const { return __builtin_popcountll(lo) + __builtin_popcountll(hi); }
};

struct Line { int cells[5]; BB mask; };

static int N = 9;
static std::vector<Line> LINES;
static std::vector<std::vector<int>> CELL_LINES;

static void build_lines(int n) {
    N = n;
    LINES.clear();
    CELL_LINES.assign(n * n, {});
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

// Compute Maker-Breaker Erdos-Selfridge potential for live windows:
// When defPlayer moves FIRST on (live), Maker needs |empty| stones to win each line.
static double es_potential(const std::vector<std::vector<int>>& live, bool def_to_move) {
    double phi = 0.0;
    for (const auto& l : live) {
        int k = (int)l.size();
        if (k == 0) return 1e9;
        phi += 1.0 / (double)(1ULL << k);
    }
    return def_to_move ? (phi * 0.5) : phi;
}

// Backtracking search for disjoint pairs covering every live window.
// Note: a pair (u, v) covers line L iff BOTH u and v are in L!
struct PairSearch {
    int n_cells;
    int m_lines;
    std::vector<BB> line_mask;       // remaining empty cells in each line
    std::vector<int> line_sz;
    std::vector<int> pair_of;        // -1 unpaired, else partner
    std::vector<uint8_t> avail;      // 1 if cell is empty & unpaired
    std::vector<uint8_t> covered;    // 1 if line already contains a pair
    std::vector<std::pair<int,int>> out_pairs;
    uint64_t nodes = 0, limit = 500000;
    bool timed_out = false;

    bool dfs(int uncov) {
        if (uncov == 0) return true;
        if (++nodes > limit) { timed_out = true; return false; }
        // MRV: pick uncovered line with fewest candidate pairs (or fail fast if 0)
        int best_l = -1, best_opts = 1e9;
        for (int i = 0; i < m_lines; i++) {
            if (covered[i]) continue;
            // collect available cells in line i
            int ac[5], na = 0;
            for (int c = 0; c < line_sz[i]; c++) {
                // extract from line_mask
            }
            (void)ac; (void)na;
        }
        return false;
    }
};

// Cleaner self-contained solver using raw vector<vector<int>> line_cells
struct ExactPairing {
    std::vector<std::vector<int>> lc;
    std::vector<std::vector<int>> cl; // cell -> line ids
    std::vector<uint8_t> used;
    std::vector<uint8_t> cov;
    std::vector<std::pair<int,int>> sol;
    uint64_t nodes = 0, limit = 2000000;
    bool hit_limit = false;

    bool solve(int uncov) {
        if (uncov == 0) return true;
        if (++nodes > limit) { hit_limit = true; return false; }
        int best_l = -1, best_n = 100;
        int best_a[5];
        for (int i = 0; i < (int)lc.size(); i++) {
            if (cov[i]) continue;
            int a[5], na = 0;
            for (int c : lc[i]) if (!used[c]) a[na++] = c;
            if (na < 2) return false;
            if (na < best_n) {
                best_n = na; best_l = i;
                for (int k = 0; k < na; k++) best_a[k] = a[k];
                if (na == 2) break;
            }
        }
        // Generate candidate pairs (u, v) in best_l, ordered by how many uncovered lines they hit!
        struct Opt { int u, v, hit; };
        Opt opts[10]; int no = 0;
        for (int i = 0; i < best_n; i++) {
            for (int j = i + 1; j < best_n; j++) {
                int u = best_a[i], v = best_a[j], h = 0;
                for (int lid : cl[u]) {
                    if (cov[lid]) continue;
                    for (int c : lc[lid]) if (c == v) { h++; break; }
                }
                opts[no++] = {u, v, h};
            }
        }
        std::sort(opts, opts + no, [](const Opt& a, const Opt& b) { return a.hit > b.hit; });
        for (int k = 0; k < no; k++) {
            int u = opts[k].u, v = opts[k].v;
            used[u] = used[v] = 1;
            int newly[32], nn = 0;
            for (int lid : cl[u]) {
                if (cov[lid]) continue;
                for (int c : lc[lid]) if (c == v) { cov[lid] = 1; newly[nn++] = lid; break; }
            }
            sol.push_back({u, v});
            if (solve(uncov - nn)) return true;
            sol.pop_back();
            for (int i = 0; i < nn; i++) cov[newly[i]] = 0;
            used[u] = used[v] = 0;
            if (hit_limit) return false;
        }
        return false;
    }
};

static bool try_pairing(int n, const std::vector<int>& opp_stones, const std::vector<int>& def_stones,
                        uint64_t limit, std::vector<std::pair<int,int>>& out, double& phi, bool& hit_lim, uint64_t& nodes_out) {
    BB opp, def;
    for (int x : opp_stones) opp.set(x);
    for (int x : def_stones) def.set(x);
    std::vector<std::vector<int>> live;
    for (const auto& L : LINES) {
        if (L.mask & def) continue;
        std::vector<int> emp;
        for (int k = 0; k < 5; k++) {
            int c = L.cells[k];
            if (!opp.has(c)) emp.push_back(c);
        }
        live.push_back(std::move(emp));
    }
    phi = es_potential(live, true);
    ExactPairing ep;
    ep.lc = live;
    ep.cl.assign(n * n, {});
    for (int i = 0; i < (int)live.size(); i++)
        for (int c : live[i]) ep.cl[c].push_back(i);
    ep.used.assign(n * n, 0);
    ep.cov.assign(live.size(), 0);
    ep.limit = limit;
    bool ok = ep.solve((int)live.size());
    out = ep.sol;
    hit_lim = ep.hit_limit;
    nodes_out = ep.nodes;
    return ok;
}

int main(int argc, char** argv) {
    int max_n = (argc > 1) ? atoi(argv[1]) : 9;
    uint64_t limit = (argc > 2) ? strtoull(argv[2], nullptr, 10) : 2000000ULL;
    for (int n = 5; n <= max_n; n++) {
        build_lines(n);
        printf("\n=== PAIRING & ERDOS-SELFRIDGE AUDIT: %dx%d (%zu lines, %d cells) ===\n", n, n, LINES.size(), n*n);
        // 1. Empty board (Black plays first, White pairs after 1.B p0? Wait: check pure empty board too!)
        {
            std::vector<std::pair<int,int>> sol; double phi; bool hl; uint64_t nd;
            bool ok = try_pairing(n, {}, {}, limit, sol, phi, hl, nd);
            printf("  EMPTY (White draws vs ALL 1.B): pairing=%s (pairs=%zu, nodes=%llu%s) | ES_phi(empty)=%.4f\n",
                   ok ? "FOUND!" : "NO", sol.size(), (unsigned long long)nd, hl ? " LIM" : "", phi);
        }
        // 2. For each canonical 1.B p0, test if White has a 2.W w0 + static pairing!
        int m = (n + 1) / 2;
        for (int r = 0; r < m; r++) {
            for (int c = 0; c <= r; c++) {
                int p0 = r * n + c;
                bool found = false;
                double best_phi = 1e9; int best_w = -1;
                int lim_hits = 0;
                std::vector<std::pair<int,int>> best_sol;
                for (int w0 = 0; w0 < n * n; w0++) {
                    if (w0 == p0) continue;
                    std::vector<std::pair<int,int>> sol; double phi; bool hl; uint64_t nd;
                    bool ok = try_pairing(n, {p0}, {w0}, std::min<uint64_t>(limit, 500000ULL), sol, phi, hl, nd);
                    if (phi < best_phi) { best_phi = phi; best_w = w0; }
                    if (hl) lim_hits++;
                    if (ok) { found = true; best_w = w0; best_sol = sol; break; }
                }
                if (found) {
                    printf("  1.B (%d,%d): STATIC PAIRING FOUND after 2.W (%d,%d)! pairs=%zu\n",
                           r, c, best_w / n, best_w % n, best_sol.size());
                } else {
                    printf("  1.B (%d,%d): no pairing (lim_hits=%d) | min ES_phi=%.4f @ 2.W (%d,%d)\n",
                           r, c, lim_hits, best_phi, best_w / n, best_w % n);
                }
            }
        }
        fflush(stdout);
    }
    return 0;
}
