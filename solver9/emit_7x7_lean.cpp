#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <string>
#include <vector>

// Exact 7x7 DrawCert emitter using shallow search + static pairing leaves!
// Emits pure Lean 4 DefCert 7 terms (with D4 symmetry expanded cleanly on leaves).
static constexpr int N = 7, CELLS = 49;
static int NL = 0;
static uint64_t L_MASK[64];

static void build_lines() {
    NL = 0;
    const int dr[4] = {0, 1, 1, 1};
    const int dc[4] = {1, 0, 1, -1};
    for (int r = 0; r < N; r++)
        for (int c = 0; c < N; c++)
            for (int d = 0; d < 4; d++) {
                int er = r + 4 * dr[d], ec = c + 4 * dc[d];
                if (er < 0 || er >= N || ec < 0 || ec >= N) continue;
                uint64_t m = 0;
                for (int k = 0; k < 5; k++)
                    m |= 1ULL << ((r + k * dr[d]) * N + (c + k * dc[d]));
                L_MASK[NL++] = m;
            }
}

static inline int sym_cell(int i, int s) {
    int y = i / N, x = i % N, m = N - 1, ny = y, nx = x;
    switch (s) {
        case 0: ny=y; nx=x; break; case 1: ny=x; nx=m-y; break;
        case 2: ny=m-y; nx=m-x; break; case 3: ny=m-x; nx=y; break;
        case 4: ny=y; nx=m-x; break; case 5: ny=m-y; nx=x; break;
        case 6: ny=x; nx=y; break; case 7: ny=m-x; nx=m-y; break;
    }
    return ny * N + nx;
}
static inline int sym_inv(int s) {
    static const int inv[8] = {0, 3, 2, 1, 4, 5, 6, 7};
    return inv[s];
}
static inline uint64_t sym_bb(uint64_t b, int s) {
    uint64_t r = 0;
    while (b) { int i = __builtin_ctzll(b); b &= b - 1; r |= 1ULL << sym_cell(i, s); }
    return r;
}

static inline int es_eval(uint64_t opp, uint64_t def, int deg[49], bool& opp_won, int& f1, int& nf) {
    memset(deg, 0, sizeof(int) * 49);
    opp_won = false; f1 = -1; nf = 0;
    int s = 0;
    for (int i = 0; i < NL; i++) {
        if (L_MASK[i] & def) continue;
        int m = __builtin_popcountll(L_MASK[i] & opp);
        if (m == 5) { opp_won = true; return 10000; }
        if (m == 4) {
            int emp = __builtin_ctzll(L_MASK[i] & ~opp);
            if (f1 == -1) { f1 = emp; nf = 1; }
            else if (f1 != emp) nf = 2;
        }
        int w = 1 << m; s += w;
        uint64_t rem = L_MASK[i] & ~opp;
        while (rem) { int c = __builtin_ctzll(rem); rem &= rem - 1; deg[c] += w; }
    }
    return s;
}

static bool find_pairing(uint64_t opp, uint64_t def, int node_lim,
                         std::vector<std::pair<int,int>>& out_pairs) {
    uint64_t lm[64]; int nl = 0;
    for (int i = 0; i < NL; i++) {
        if (L_MASK[i] & def) continue;
        uint64_t rem = L_MASK[i] & ~opp;
        if (__builtin_popcountll(rem) < 2) return false;
        lm[nl++] = rem;
    }
    if (nl == 0) { out_pairs.clear(); return true; }
    uint64_t cl[49] = {0};
    for (int i = 0; i < nl; i++) {
        uint64_t r = lm[i];
        while (r) { int c = __builtin_ctzll(r); r &= r - 1; cl[c] |= 1ULL << i; }
    }
    uint64_t all = (nl == 64) ? ~0ULL : ((1ULL << nl) - 1ULL);
    uint64_t avail = ((1ULL << 49) - 1ULL) & ~(opp | def);
    int nodes = 0;
    std::pair<int,int> stk[32]; int depth = 0;
    auto dfs = [&](auto& self, uint64_t u, uint64_t av) -> bool {
        if (u == 0) { out_pairs.assign(stk, stk + depth); return true; }
        if (++nodes > node_lim) return false;
        int best_n = 100; uint64_t best_m = 0;
        uint64_t t = u;
        while (t) {
            int i = __builtin_ctzll(t); t &= t - 1;
            uint64_t rem = lm[i] & av;
            int cnt = __builtin_popcountll(rem);
            if (cnt < 2) return false;
            if (cnt < best_n) { best_n = cnt; best_m = rem; if (cnt == 2) break; }
        }
        int ac[5], na = 0;
        while (best_m) { ac[na++] = __builtin_ctzll(best_m); best_m &= best_m - 1; }
        struct Opt { int u, v; uint64_t h; int cnt; } opts[10]; int no = 0;
        for (int i = 0; i < na; i++)
            for (int j = i + 1; j < na; j++) {
                uint64_t h = cl[ac[i]] & cl[ac[j]] & u;
                opts[no++] = {ac[i], ac[j], h, __builtin_popcountll(h)};
            }
        std::sort(opts, opts + no, [](const Opt& a, const Opt& b) { return a.cnt > b.cnt; });
        for (int k = 0; k < no; k++) {
            uint64_t bit = (1ULL << opts[k].u) | (1ULL << opts[k].v);
            stk[depth++] = {opts[k].u, opts[k].v};
            if (self(self, u & ~opts[k].h, av & ~bit)) return true;
            depth--;
            if (nodes > node_lim) return false;
        }
        return false;
    };
    return dfs(dfs, all, avail);
}

struct Cert {
    int kind = 0; // 0 = pairLeaf, 1 = step, 2 = esLeaf
    int d = -1;
    std::vector<std::pair<int,int>> pairs;
    std::vector<std::pair<int, std::shared_ptr<Cert>>> replies;
};

static std::shared_ptr<Cert> sym_cert(const std::shared_ptr<Cert>& c, int s) {
    auto r = std::make_shared<Cert>();
    r->kind = c->kind;
    if (c->kind == 0) {
        for (auto [u, v] : c->pairs) r->pairs.push_back({sym_cell(u, s), sym_cell(v, s)});
    } else if (c->kind == 3) {
        r->d = sym_cell(c->d, s);
        for (auto [u, v] : c->pairs) r->pairs.push_back({sym_cell(u, s), sym_cell(v, s)});
    } else if (c->kind == 1) {
        r->d = sym_cell(c->d, s);
        for (auto& [m, sub] : c->replies) r->replies.push_back({sym_cell(m, s), sym_cert(sub, s)});
    }
    return r;
}

static uint64_t g_nodes = 0, g_cert_nodes = 0;
static int g_pair_lim = 30000;

static std::shared_ptr<Cert> solve_def(uint64_t opp, uint64_t def, int def_left) {
    g_nodes++;
    int deg[49]; bool ow = false; int f1 = -1, nf = 0;
    int s = es_eval(opp, def, deg, ow, f1, nf);
    if (ow || nf >= 2) return nullptr;
    if (s < 32) { auto c = std::make_shared<Cert>(); c->kind = 2; g_cert_nodes++; return c; }
    std::vector<std::pair<int,int>> ps;
    if (find_pairing(opp, def, g_pair_lim, ps)) {
        auto c = std::make_shared<Cert>(); c->kind = 0; c->pairs = std::move(ps); g_cert_nodes++; return c;
    }
    if (def_left <= 0) return nullptr;

    int cands[49], nc = 0;
    if (nf == 1) cands[nc++] = f1;
    else {
        uint64_t emp = ((1ULL << 49) - 1ULL) & ~(opp | def);
        struct CD { int c, d; } tmp[49]; int nt = 0;
        while (emp) { int c = __builtin_ctzll(emp); emp &= emp - 1; if (deg[c] > 0) tmp[nt++] = {c, deg[c]}; }
        std::sort(tmp, tmp + nt, [](const CD& a, const CD& b) { return a.d > b.d; });
        for (int i = 0; i < nt; i++) cands[nc++] = tmp[i].c;
    }
    int try_n = (nf == 1) ? 1 : std::min(nc, def_left == 1 ? 20 : (def_left == 2 ? 12 : 6));
    // Stabilizer of (opp, def)
    std::vector<int> stab;
    for (int sy = 0; sy < 8; sy++)
        if (sym_bb(opp, sy) == opp && sym_bb(def, sy) == def) stab.push_back(sy);

    for (int i = 0; i < try_n; i++) {
        int d = cands[i];
        uint64_t def2 = def | (1ULL << d);
        if (find_pairing(opp, def2, g_pair_lim, ps)) {
            auto c = std::make_shared<Cert>(); c->kind = 1; c->d = d;
            // For every Maker reply m, erasePos m P is valid! We store pairLeaf as fallback — wait,
            // in DrawCert.checkDef, step checks lookup(m) on b.set d.set m!
            // If we emit a special 1-move wrapper with Pairing.pairing_prevents_win directly, ZERO branching!
            auto lf = std::make_shared<Cert>(); lf->kind = 0; lf->pairs = std::move(ps);
            c->replies.clear(); c->pairs = lf->pairs; c->kind = 3; // kind 3 = step d then immediate pairLeaf P!
            g_cert_nodes++; return c;
        }
        if (def_left == 1) continue;
        int deg2[49]; bool ow2 = false; int f2 = -1, nf2 = 0;
        int s2 = es_eval(opp, def2, deg2, ow2, f2, nf2);
        if (nf2 >= 1) continue;
        if (s2 < 32) {
            auto c = std::make_shared<Cert>(); c->kind = 1; c->d = d;
            c->replies.clear(); // fallback esLeaf covers ALL replies? Wait check s2 + max deg2!
            bool all_es = true;
            uint64_t emp2 = ((1ULL << 49) - 1ULL) & ~(opp | def2);
            while (emp2) { int m = __builtin_ctzll(emp2); emp2 &= emp2 - 1; if (s2 + deg2[m] >= 32) { all_es = false; break; } }
            if (all_es) { g_cert_nodes++; return c; }
        }
        // Stabilizer of (opp, def2) for deduplicating Maker replies!
        std::vector<int> stab2;
        for (int sy = 0; sy < 8; sy++)
            if (sym_bb(opp, sy) == opp && sym_bb(def2, sy) == def2) stab2.push_back(sy);
        uint64_t emp2 = ((1ULL << 49) - 1ULL) & ~(opp | def2);
        struct MR { int m, sa; } mrs[49]; int nm = 0;
        while (emp2) {
            int m = __builtin_ctzll(emp2); emp2 &= emp2 - 1;
            if (s2 + deg2[m] >= 32) mrs[nm++] = {m, s2 + deg2[m]};
        }
        std::sort(mrs, mrs + nm, [](const MR& a, const MR& b) { return a.sa > b.sa; });
        std::vector<std::pair<int, std::shared_ptr<Cert>>> reps;
        uint64_t covered_m = 0;
        bool ok = true;
        for (int j = 0; j < nm; j++) {
            int m = mrs[j].m;
            if ((covered_m >> m) & 1ULL) continue;
            uint64_t opp2 = opp | (1ULL << m);
            auto sub = solve_def(opp2, def2, def_left - 1);
            if (!sub) { ok = false; break; }
            for (int sy : stab2) {
                int m2 = sym_cell(m, sy);
                if (!((covered_m >> m2) & 1ULL)) {
                    covered_m |= 1ULL << m2;
                    reps.push_back({m2, sy == 0 ? sub : sym_cert(sub, sy)});
                }
            }
        }
        if (ok) {
            auto c = std::make_shared<Cert>(); c->kind = 1; c->d = d; c->replies = std::move(reps);
            g_cert_nodes++; return c;
        }
    }
    return nullptr;
}

static void write_cert(FILE* f, const std::shared_ptr<Cert>& c) {
    if (!c) return;
    if (c->kind == 0) {
        fprintf(f, "(.pairLeaf [");
        for (size_t i = 0; i < c->pairs.size(); i++) {
            if (i) fprintf(f, ", ");
            fprintf(f, "((%d, %d), (%d, %d))", c->pairs[i].first/7, c->pairs[i].first%7,
                    c->pairs[i].second/7, c->pairs[i].second%7);
        }
        fprintf(f, "])");
    } else if (c->kind == 3) {
        fprintf(f, "(.stepPair (%d, %d) [", c->d/7, c->d%7);
        for (size_t i = 0; i < c->pairs.size(); i++) {
            if (i) fprintf(f, ", ");
            fprintf(f, "((%d, %d), (%d, %d))", c->pairs[i].first/7, c->pairs[i].first%7,
                    c->pairs[i].second/7, c->pairs[i].second%7);
        }
        fprintf(f, "])");
    } else if (c->kind == 1) {
        fprintf(f, "(.step (%d, %d) [", c->d/7, c->d%7);
        for (size_t i = 0; i < c->replies.size(); i++) {
            if (i) fprintf(f, ", ");
            fprintf(f, "((%d, %d), ", c->replies[i].first/7, c->replies[i].first%7);
            write_cert(f, c->replies[i].second);
            fprintf(f, ")");
        }
        fprintf(f, "] .esLeaf)");
    } else {
        fprintf(f, ".esLeaf");
    }
}

static size_t count_leaves(const std::shared_ptr<Cert>& c) {
    if (!c) return 0;
    if (c->kind != 1) return 1;
    size_t s = 0;
    for (auto& [m, sub] : c->replies) s += count_leaves(sub);
    return s;
}

int main(int argc, char** argv) {
    build_lines();
    int only_r = (argc > 1) ? atoi(argv[1]) : -1;
    int only_c = (argc > 2) ? atoi(argv[2]) : -1;
    printf("=== 7x7 CERTIFICATE SIZE & FEASIBILITY AUDIT (WHITE + BLACK) ===\n");
    for (int r = 0; r < 4; r++) {
        for (int c = 0; c <= r; c++) {
            if (only_r >= 0 && (r != only_r || c != only_c)) continue;
            uint64_t p0 = 1ULL << (r * 7 + c);
            g_nodes = g_cert_nodes = 0;
            auto t0 = std::chrono::steady_clock::now();
            std::shared_ptr<Cert> wc = nullptr;
            int wd = 0;
            for (int dl = 2; dl <= 4 && !wc; dl++) { wc = solve_def(p0, 0, dl); wd = dl; }
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("  W 1.B (%d,%d): %s dl=%d leaves=%zu nodes=%llu (%.3fs)\n",
                   r, c, wc ? "OK" : "FAIL", wd, count_leaves(wc), (unsigned long long)g_nodes, dt);
            fflush(stdout);
            // Emit white cert? Count kind==3 leaves (1 per stepPair)!
            FILE* wf = nullptr;
            char fn[128];
            snprintf(fn, sizeof(fn), "/Users/hkk/code/toys/wuziqi/solver9/w7_%d%d.txt", r, c);
            wf = fopen(fn, "w");
            if (wf && wc) { write_cert(wf, wc); fprintf(wf, "\n"); fclose(wf); }
            else if (wf) fclose(wf);
            // Also emit D4-deduped black certs!
            snprintf(fn, sizeof(fn), "/Users/hkk/code/toys/wuziqi/solver9/b7_%d%d.txt", r, c);
            FILE* bf = fopen(fn, "w");
            uint64_t stab_done = 0;
            std::vector<int> stab;
            for (int sy = 0; sy < 8; sy++) if (sym_bb(p0, sy) == p0) stab.push_back(sy);
            size_t b_leaves = 0; int b_ok = 0, b_tot = 0, b_max_dl = 0;
            auto tb = std::chrono::steady_clock::now();
            for (int w0 = 0; w0 < 49; w0++) {
                if (w0 == r * 7 + c) continue;
                if ((stab_done >> w0) & 1ULL) continue;
                for (int sy : stab) stab_done |= 1ULL << sym_cell(w0, sy);
                b_tot++;
                std::shared_ptr<Cert> bc = nullptr; int bd = 0;
                for (int dl = 1; dl <= 3 && !bc; dl++) { bc = solve_def(1ULL << w0, p0, dl); bd = dl; }
                if (bc) {
                    b_ok++; b_leaves += count_leaves(bc); if (bd > b_max_dl) b_max_dl = bd;
                    if (bf) { fprintf(bf, "%d %d ", w0/7, w0%7); write_cert(bf, bc); fprintf(bf, "\n"); }
                }
            }
            if (bf) fclose(bf);
            double dtb = std::chrono::duration<double>(std::chrono::steady_clock::now() - tb).count();
            printf("  B 1.B (%d,%d): %d/%d ok max_dl=%d leaves=%zu (%.3fs)\n",
                   r, c, b_ok, b_tot, b_max_dl, b_leaves, dtb);
            fflush(stdout);
        }
    }
    return 0;
}
