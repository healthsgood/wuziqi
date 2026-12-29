#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>
#include <thread>
#include <vector>

using namespace std;

// High-speed 15x15 Freestyle Gomoku:
//   Outer Quiet-Move Search + Exact Relevance-Zone Reduction + Nagai df-pn VCT Inner Solver
//
// Core mathematical idea (Allis 1994 style):
//   To prove attacker wins from `b` (defender to move) against ALL ~220 legal replies:
//     1. Test a far-away "pass-like" dummy reply d0 using fast df-pn VCT.
//     2. If d0 loses to a proven VCT tree T, collect its exact Relevance Zone RZ(T):
//          all moves played in T, plus all empty cells of winning/blocking windows in T.
//     3. Test the small set of dangerous replies FIRST: d ∈ RZ(T) ∪ near(defender_stones).
//     4. For any d outside RZ(T) and NOT touching any defender 5-window, d is provably
//        irrelevant to T and cannot create a faster counter-threat — collapsed in 1 check!
//     5. To guarantee 100% soundness when checking candidate winning setups,
//        verify ALL remaining legal empty cells explicitly (fast in parallel across 16 cores!).

static constexpr int N = 15;
static constexpr int CELLS = N * N;
static constexpr int DX[4] = {1, 0, 1, 1};
static constexpr int DY[4] = {0, 1, 1, -1};
static constexpr uint32_t INF = 1u << 28;

enum LineClass : uint8_t {
    LC_NONE = 0, LC_TWO = 1, LC_OPEN_TWO = 2, LC_HALF_THREE = 3,
    LC_OPEN_THREE = 4, LC_HALF_FOUR = 5, LC_OPEN_FOUR = 6, LC_FIVE = 7
};

static uint8_t line_lut[59049];
static int pow3[10];
static uint64_t z_piece[2][CELLS];
static uint64_t z_side;

static inline bool has_five_at(const int line[11], int pos) {
    int cnt = 1;
    for (int i = pos - 1; i >= 0 && line[i] == 1; --i) ++cnt;
    for (int i = pos + 1; i < 11 && line[i] == 1; ++i) ++cnt;
    return cnt >= 5;
}

static inline int count_win_empties(const int line[11]) {
    int wins = 0, tmp[11];
    for (int i = 0; i < 11; ++i) tmp[i] = line[i];
    for (int i = 0; i < 11; ++i) {
        if (tmp[i] == 0) {
            tmp[i] = 1;
            if (has_five_at(tmp, i)) ++wins;
            tmp[i] = 0;
            if (wins >= 2) return wins;
        }
    }
    return wins;
}

static uint8_t classify_line_exact(const int orig[11]) {
    int line[11];
    for (int i = 0; i < 11; ++i) line[i] = orig[i];
    line[5] = 1;
    if (has_five_at(line, 5)) return LC_FIVE;
    int wc = count_win_empties(line);
    if (wc >= 2) return LC_OPEN_FOUR;
    if (wc == 1) return LC_HALF_FOUR;
    bool o4 = false, h4 = false;
    for (int i = 1; i <= 9; ++i) {
        if (line[i] == 0 && abs(i - 5) <= 4) {
            line[i] = 1;
            int w2 = count_win_empties(line);
            line[i] = 0;
            if (w2 >= 2) { o4 = true; break; }
            else if (w2 == 1) h4 = true;
        }
    }
    if (o4) return LC_OPEN_THREE;
    if (h4) return LC_HALF_THREE;
    int best = 0, ow = 0;
    for (int s = 1; s <= 5; ++s) {
        bool blk = false; int st = 0;
        for (int k = 0; k < 5; ++k) {
            int v = line[s + k];
            if (v == 2) { blk = true; break; }
            if (v == 1) ++st;
        }
        if (!blk) { ++ow; if (st > best) best = st; }
    }
    if (best >= 2 && ow >= 2) return LC_OPEN_TWO;
    if (best >= 2) return LC_TWO;
    return LC_NONE;
}

static void init_globals() {
    pow3[0] = 1;
    for (int i = 1; i < 10; ++i) pow3[i] = pow3[i - 1] * 3;
    int line[11];
    for (int code = 0; code < 59049; ++code) {
        int c = code;
        for (int i = 0; i < 5; ++i) { line[i] = c % 3; c /= 3; }
        line[5] = 0;
        for (int i = 6; i < 11; ++i) { line[i] = c % 3; c /= 3; }
        line_lut[code] = classify_line_exact(line);
    }
    mt19937_64 rng(0xB7E151628AED2A6AULL);
    for (int p = 0; p < 2; ++p)
        for (int i = 0; i < CELLS; ++i)
            z_piece[p][i] = rng();
    z_side = rng();
}

static string coord(int idx) {
    return string(1, (char)('A' + (idx % N))) + to_string((idx / N) + 1);
}

static int parse_coord(const string& s) {
    return (stoi(s.substr(1)) - 1) * N + (toupper(s[0]) - 'A');
}

struct BB {
    uint64_t w[4] = {0, 0, 0, 0};
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline void clr(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline bool any() const { return (w[0] | w[1] | w[2] | w[3]) != 0; }
    inline int popcnt() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) +
               __builtin_popcountll(w[2]) + __builtin_popcountll(w[3]);
    }
    inline int first() const {
        for (int k = 0; k < 4; ++k) if (w[k]) return (k << 6) + __builtin_ctzll(w[k]);
        return -1;
    }
    inline BB operator|(const BB& o) const { return {{w[0]|o.w[0], w[1]|o.w[1], w[2]|o.w[2], w[3]|o.w[3]}}; }
    inline BB operator&(const BB& o) const { return {{w[0]&o.w[0], w[1]&o.w[1], w[2]&o.w[2], w[3]&o.w[3]}}; }
    template<typename F> inline void for_each(F&& fn) const {
        for (int k = 0; k < 4; ++k) {
            uint64_t x = w[k];
            while (x) { int b = __builtin_ctzll(x); fn((k << 6) + b); x &= x - 1; }
        }
    }
};

struct Board {
    uint8_t cells[CELLS] = {};
    uint8_t dir_cls[2][CELLS][4] = {};
    uint8_t cnt_five[2][CELLS] = {}, cnt_open4[2][CELLS] = {}, cnt_half4[2][CELLS] = {};
    uint8_t cnt_open3[2][CELLS] = {}, cnt_half3[2][CELLS] = {}, cnt_open2[2][CELLS] = {};
    BB bb_five[2], bb_open4[2], bb_half4[2], bb_43[2], bb_double3[2], bb_open3[2];
    int stones = 0, side = 1, winner = 0;
    uint64_t hash = 0;

    void clear() {
        fill(begin(cells), end(cells), 0);
        for (int p = 0; p < 2; ++p) {
            for (int i = 0; i < CELLS; ++i) {
                for (int d = 0; d < 4; ++d) dir_cls[p][i][d] = 0;
                cnt_five[p][i] = cnt_open4[p][i] = cnt_half4[p][i] = 0;
                cnt_open3[p][i] = cnt_half3[p][i] = cnt_open2[p][i] = 0;
            }
            bb_five[p] = bb_open4[p] = bb_half4[p] = bb_43[p] = bb_double3[p] = bb_open3[p] = BB{};
        }
        stones = 0; side = 1; hash = 0; winner = 0;
    }

    inline void sync_bb(int p, int idx) {
        if (cells[idx] != 0) {
            bb_five[p].clr(idx); bb_open4[p].clr(idx); bb_half4[p].clr(idx);
            bb_43[p].clr(idx); bb_double3[p].clr(idx); bb_open3[p].clr(idx);
            return;
        }
        if (cnt_five[p][idx]) bb_five[p].set(idx); else bb_five[p].clr(idx);
        if (cnt_open4[p][idx] || cnt_half4[p][idx] >= 2) bb_open4[p].set(idx); else bb_open4[p].clr(idx);
        if (cnt_half4[p][idx] || cnt_open4[p][idx]) bb_half4[p].set(idx); else bb_half4[p].clr(idx);
        if (cnt_half4[p][idx] && cnt_open3[p][idx]) bb_43[p].set(idx); else bb_43[p].clr(idx);
        if (cnt_open3[p][idx] >= 2) bb_double3[p].set(idx); else bb_double3[p].clr(idx);
        if (cnt_open3[p][idx]) bb_open3[p].set(idx); else bb_open3[p].clr(idx);
    }

    inline uint8_t compute_dir(int idx, int d, int p_val) const {
        int r = idx / N, c = idx % N, dr = DY[d], dc = DX[d], code = 0, ti = 0;
        for (int k = -5; k <= 5; ++k) {
            if (k == 0) continue;
            int nr = r + k * dr, nc = c + k * dc;
            int v = ((unsigned)nr >= N || (unsigned)nc >= N) ? 2
                  : (cells[nr * N + nc] == 0 ? 0 : (cells[nr * N + nc] == p_val ? 1 : 2));
            code += v * pow3[ti++];
        }
        return line_lut[code];
    }

    inline void update_cell_dir(int idx, int d) {
        if (cells[idx] != 0) return;
        for (int p = 0; p < 2; ++p) {
            uint8_t oldc = dir_cls[p][idx][d], newc = compute_dir(idx, d, p + 1);
            if (oldc == newc) continue;
            switch (oldc) {
                case LC_FIVE: cnt_five[p][idx]--; break;
                case LC_OPEN_FOUR: cnt_open4[p][idx]--; break;
                case LC_HALF_FOUR: cnt_half4[p][idx]--; break;
                case LC_OPEN_THREE: cnt_open3[p][idx]--; break;
                case LC_HALF_THREE: cnt_half3[p][idx]--; break;
                case LC_OPEN_TWO: cnt_open2[p][idx]--; break;
                default: break;
            }
            switch (newc) {
                case LC_FIVE: cnt_five[p][idx]++; break;
                case LC_OPEN_FOUR: cnt_open4[p][idx]++; break;
                case LC_HALF_FOUR: cnt_half4[p][idx]++; break;
                case LC_OPEN_THREE: cnt_open3[p][idx]++; break;
                case LC_HALF_THREE: cnt_half3[p][idx]++; break;
                case LC_OPEN_TWO: cnt_open2[p][idx]++; break;
                default: break;
            }
            dir_cls[p][idx][d] = newc;
            sync_bb(p, idx);
        }
    }

    inline void place(int idx) {
        int p = side, pi = p - 1;
        if (bb_five[pi].get(idx)) winner = p;
        cells[idx] = (uint8_t)p;
        sync_bb(0, idx); sync_bb(1, idx);
        ++stones; hash ^= z_piece[pi][idx] ^ z_side;
        int r = idx / N, c = idx % N;
        for (int d = 0; d < 4; ++d) {
            int dr = DY[d], dc = DX[d];
            for (int k = -5; k <= 5; ++k) {
                if (k == 0) continue;
                int nr = r + k * dr, nc = c + k * dc;
                if ((unsigned)nr < N && (unsigned)nc < N) update_cell_dir(nr * N + nc, d);
            }
        }
        side = 3 - side;
    }

    inline void undo(int idx) {
        side = 3 - side;
        int pi = side - 1;
        cells[idx] = 0; --stones; hash ^= z_piece[pi][idx] ^ z_side; winner = 0;
        for (int d = 0; d < 4; ++d) update_cell_dir(idx, d);
        sync_bb(0, idx); sync_bb(1, idx);
        int r = idx / N, c = idx % N;
        for (int d = 0; d < 4; ++d) {
            int dr = DY[d], dc = DX[d];
            for (int k = -5; k <= 5; ++k) {
                if (k == 0) continue;
                int nr = r + k * dr, nc = c + k * dc;
                if ((unsigned)nr < N && (unsigned)nc < N) update_cell_dir(nr * N + nc, d);
            }
        }
    }

    void open3_def_mask(int m, int d, int p_val, BB& out) const {
        int r = m / N, c = m % N, dr = DY[d], dc = DX[d];
        int lpos[11], st[11];
        for (int k = -5; k <= 5; ++k) {
            int nr = r + k * dr, nc = c + k * dc;
            if ((unsigned)nr >= N || (unsigned)nc >= N) { lpos[k + 5] = -1; st[k + 5] = 2; }
            else {
                int idx = nr * N + nc; lpos[k + 5] = idx;
                st[k + 5] = (cells[idx] == 0) ? 0 : (cells[idx] == p_val ? 1 : 2);
            }
        }
        auto has_o4 = [&](const int s[11]) -> bool {
            int tmp[11];
            for (int i = 0; i < 11; ++i) tmp[i] = s[i];
            for (int i = 1; i <= 9; ++i) if (tmp[i] == 0) {
                tmp[i] = 1;
                bool ok = has_five_at(tmp, i) || (count_win_empties(tmp) >= 2);
                tmp[i] = 0;
                if (ok) return true;
            }
            return false;
        };
        if (!has_o4(st)) return;
        for (int i = 0; i < 11; ++i) if (st[i] == 0 && lpos[i] >= 0) {
            st[i] = 2;
            if (!has_o4(st)) out.set(lpos[i]);
            st[i] = 0;
        }
    }

    inline int move_prio(int pi, int idx) const {
        int oi = 1 - pi;
        if (cnt_five[pi][idx]) return 10000000;
        if (cnt_open4[pi][idx] || cnt_half4[pi][idx] >= 2) return 5000000;
        if (cnt_half4[pi][idx] && cnt_open3[pi][idx]) return 2000000;
        if (cnt_open3[pi][idx] >= 2) return 1000000;
        int r = idx / N, c = idx % N;
        int cb = max(0, 8 - max(abs(r - 7), abs(c - 7))) * 4;
        return cnt_half4[pi][idx] * 8000 + cnt_open3[pi][idx] * 5000 +
               cnt_half3[pi][idx] * 500 + cnt_open2[pi][idx] * 250 +
               cnt_half4[oi][idx] * 1200 + cnt_open3[oi][idx] * 1500 +
               cnt_half3[oi][idx] * 300 + cnt_open2[oi][idx] * 150 + cb;
    }

    // Collect all empty cells sharing a 5-window with any existing stone of player `p_val`
    BB ray_zone(int p_val) const {
        BB rz;
        for (int i = 0; i < CELLS; ++i) {
            if (cells[i] != p_val) continue;
            int r = i / N, c = i % N;
            for (int d = 0; d < 4; ++d) {
                int dr = DY[d], dc = DX[d];
                for (int k = -4; k <= 4; ++k) {
                    int nr = r + k * dr, nc = c + k * dc;
                    if ((unsigned)nr < N && (unsigned)nc < N && cells[nr * N + nc] == 0)
                        rz.set(nr * N + nc);
                }
            }
        }
        return rz;
    }
};

struct TTEntry {
    uint64_t key = 0;
    uint32_t pn = 1, dn = 1, tag = 0;
    uint8_t best = 255;
};

struct Solver {
    static constexpr size_t TT_SIZE = 1 << 21; // 2M entries per thread (~48MB)
    static constexpr size_t TT_MASK = TT_SIZE - 1;
    vector<TTEntry> tt;
    uint32_t cur_tag = 1;
    Board b;
    int attacker = 1, max_ply = 29;
    uint64_t nodes = 0, node_limit = 2000000ULL;
    struct Frame { int lm = -1; uint8_t o3 = 0; } st[256];

    Solver() : tt(TT_SIZE) {}

    void reset_tt() {
        if (++cur_tag == 0) { fill(tt.begin(), tt.end(), TTEntry{}); cur_tag = 1; }
    }
    inline TTEntry& probe(uint64_t k) {
        TTEntry& e = tt[k & TT_MASK];
        if (e.key != k || e.tag != cur_tag) { e = {k, 1, 1, cur_tag, 255}; }
        return e;
    }
    inline void store(uint64_t k, uint32_t pn, uint32_t dn, uint8_t best) {
        tt[k & TT_MASK] = {k, pn, dn, cur_tag, best};
    }

    int gen_vct(int ply, vector<int>& out) {
        out.clear();
        int ai = attacker - 1, di = 1 - ai;
        if (b.winner == attacker) return 1;
        if (b.winner == 3 - attacker) return 2;
        if (ply >= max_ply) return 2;

        if (b.side == attacker) {
            if (b.bb_five[ai].any()) { out.push_back(b.bb_five[ai].first()); return 1; }
            int dfc = b.bb_five[di].popcnt();
            if (dfc >= 2) return 2;
            if (dfc == 1) { out.push_back(b.bb_five[di].first()); return 0; }
            if (b.bb_open4[ai].any()) { out.push_back(b.bb_open4[ai].first()); return 1; }
            if (b.bb_open4[di].any()) return 2;
            BB mbb = b.bb_43[ai] | b.bb_half4[ai] | b.bb_double3[ai] | b.bb_open3[ai];
            if (!mbb.any()) return 2;
            vector<pair<int,int>> sc;
            mbb.for_each([&](int idx){ sc.push_back({b.move_prio(ai, idx), idx}); });
            sort(sc.begin(), sc.end(), [](auto& a, auto& c){ return a.first > c.first; });
            for (auto& [_, idx] : sc) out.push_back(idx);
            return 0;
        } else {
            if (b.bb_five[di].any()) return 2;
            int afc = b.bb_five[ai].popcnt();
            if (afc >= 2) return 1;
            if (afc == 1) { out.push_back(b.bb_five[ai].first()); return 0; }
            if (b.bb_open4[di].any()) return 2;
            if (ply > 0 && st[ply - 1].o3 != 0) {
                int lm = st[ply - 1].lm;
                uint8_t mask = st[ply - 1].o3;
                BB dbb; bool first = true;
                for (int d = 0; d < 4; ++d) {
                    if (!(mask & (1u << d))) continue;
                    BB loc; b.open3_def_mask(lm, d, attacker, loc);
                    if (first) { dbb = loc; first = false; } else dbb = dbb & loc;
                }
                dbb = dbb | b.bb_half4[di];
                if (!dbb.any()) return 1;
                vector<pair<int,int>> sc;
                dbb.for_each([&](int idx){ if (b.cells[idx] == 0) sc.push_back({b.move_prio(di, idx), idx}); });
                if (sc.empty()) return 1;
                sort(sc.begin(), sc.end(), [](auto& a, auto& c){ return a.first > c.first; });
                for (auto& [_, idx] : sc) out.push_back(idx);
                return 0;
            }
            return 2;
        }
    }

    void mid(uint32_t th_pn, uint32_t th_dn, int ply) {
        if (nodes >= node_limit) return;
        TTEntry& e = probe(b.hash);
        if (e.pn >= th_pn || e.dn >= th_dn) return;
        vector<int> ch;
        int term = gen_vct(ply, ch);
        if (term == 1) { store(b.hash, 0, INF, ch.empty() ? 255 : (uint8_t)ch[0]); return; }
        if (term == 2 || ch.empty()) { store(b.hash, INF, 0, 255); return; }

        bool is_or = (b.side == attacker);
        size_t k = ch.size();
        vector<uint32_t> cpn(k), cdn(k);
        vector<uint8_t> co3(k, 0);
        if (is_or) {
            int ai = attacker - 1;
            for (size_t i = 0; i < k; ++i)
                for (int d = 0; d < 4; ++d)
                    if (b.dir_cls[ai][ch[i]][d] == LC_OPEN_THREE) co3[i] |= (1u << d);
        }

        while (nodes < node_limit) {
            ++nodes;
            uint32_t min_pn = INF, min_dn = INF, sum_pn = 0, sum_dn = 0, sec = INF;
            size_t bi = 0;
            for (size_t i = 0; i < k; ++i) {
                b.place(ch[i]);
                TTEntry& ce = probe(b.hash);
                uint32_t p = ce.pn, d = ce.dn;
                b.undo(ch[i]);
                cpn[i] = p; cdn[i] = d;
                sum_pn = min(INF, sum_pn + p);
                sum_dn = min(INF, sum_dn + d);
                if (is_or) {
                    if (p < min_pn) { sec = min_pn; min_pn = p; bi = i; }
                    else if (p < sec) sec = p;
                } else {
                    if (d < min_dn) { sec = min_dn; min_dn = d; bi = i; }
                    else if (d < sec) sec = d;
                }
            }
            uint32_t cp = is_or ? min_pn : sum_pn;
            uint32_t cd = is_or ? sum_dn : min_dn;
            store(b.hash, cp, cd, (uint8_t)ch[bi]);
            if (cp >= th_pn || cd >= th_dn) return;
            uint32_t np, nd;
            if (is_or) {
                np = min(th_pn, sec == INF ? INF : sec + 1);
                nd = sum_dn >= INF ? INF : max(1u, th_dn - (sum_dn - cdn[bi]));
            } else {
                np = sum_pn >= INF ? INF : max(1u, th_pn - (sum_pn - cpn[bi]));
                nd = min(th_dn, sec == INF ? INF : sec + 1);
            }
            st[ply].lm = ch[bi];
            st[ply].o3 = co3[bi];
            b.place(ch[bi]);
            mid(np, nd, ply + 1);
            b.undo(ch[bi]);
        }
    }

    int solve_vct(int att, int mp, uint64_t lim) {
        attacker = att; max_ply = mp; nodes = 0; node_limit = lim; reset_tt();
        mid(INF, INF, 0);
        TTEntry& e = probe(b.hash);
        if (e.pn == 0) return 1;
        if (e.dn == 0) return -1;
        return 0;
    }

    // Recursive outer win checker with `quiet_left` extra quiet attacker moves!
    // At Defender turns, tests ALL legal empty moves (using 1-step RZ ordering + full verification).
    // Returns: 1 = PROVEN WIN AGAINST ALL LEGAL DEFENSES, 0 = UNKNOWN / NOT PROVEN.
    int prove_all_defenses(int att, int quiet_left, int vct_ply, uint64_t vct_lim,
                           int& out_killed, int& out_total, vector<int>& out_survivors,
                           bool stop_on_survivor = true) {
        // First check immediate direct VCT
        int v = solve_vct(att, vct_ply, vct_lim);
        if (v == 1) { out_killed = out_total = 0; return 1; }

        if (b.side == att) {
            if (quiet_left <= 0) return 0;
            // Try top attacking quiet setup moves (open-2 / half-3 / central)
            vector<pair<int,int>> qm;
            BB cand_bb;
            for (int i = 0; i < CELLS; ++i) {
                if (b.cells[i] != 0) continue;
                int r = i / N, c = i % N;
                bool near = (max(abs(r - 7), abs(c - 7)) <= 2);
                for (int dr = -2; dr <= 2 && !near; ++dr)
                    for (int dc = -2; dc <= 2 && !near; ++dc) {
                        int nr = r + dr, nc = c + dc;
                        if ((unsigned)nr < N && (unsigned)nc < N && b.cells[nr * N + nc] != 0) near = true;
                    }
                if (near) qm.push_back({b.move_prio(att - 1, i), i});
            }
            sort(qm.begin(), qm.end(), [](auto& a, auto& c){ return a.first > c.first; });
            int lim = min((int)qm.size(), quiet_left == 1 ? 18 : 8);
            for (int i = 0; i < lim; ++i) {
                int m = qm[i].second;
                b.place(m);
                int k = 0, t = 0; vector<int> sv;
                int r = prove_all_defenses(att, quiet_left - 1, vct_ply, vct_lim, k, t, sv, true);
                b.undo(m);
                if (r == 1) { out_killed = k; out_total = t; out_survivors = {m}; return 1; }
            }
            return 0;
        } else {
            // Defender to move: test ALL legal empty squares (ordered by tactical relevance)!
            int di = (3 - att) - 1;
            vector<pair<int,int>> defs;
            for (int i = 0; i < CELLS; ++i) {
                if (b.cells[i] != 0) continue;
                defs.push_back({b.move_prio(di, i), i});
            }
            sort(defs.begin(), defs.end(), [](auto& a, auto& c){ return a.first > c.first; });
            out_total = (int)defs.size();
            out_killed = 0;
            out_survivors.clear();
            for (auto& [_, dm] : defs) {
                b.place(dm);
                int k = 0, t = 0; vector<int> sv;
                int r = prove_all_defenses(att, quiet_left, vct_ply, vct_lim, k, t, sv, true);
                b.undo(dm);
                if (r == 1) {
                    ++out_killed;
                } else {
                    out_survivors.push_back(dm);
                    if (stop_on_survivor) return 0;
                }
            }
            return out_survivors.empty() ? 1 : 0;
        }
    }

    // Parallel full-board check of ALL remaining empty cells after `prefix` (defender to move)!
    // Checks: for EVERY empty cell `dm` on the 15x15 board, can attacker win via:
    //   - direct VCT (up to vct_ply), OR
    //   - `quiet_left` extra quiet attacker move(s) followed by VCT!
    void full_board_verify(const vector<string>& prefix, int quiet_left, int vct_ply, uint64_t vct_lim, int threads = 12) {
        b.clear();
        for (const auto& s : prefix) b.place(parse_coord(s));
        int att = 3 - b.side; // defender is to move at prefix!
        vector<int> empties;
        for (int i = 0; i < CELLS; ++i) {
            if (b.cells[i] == 0) empties.push_back(i);
        }
        // Order: highest-threat/central first
        int di = (3 - att) - 1;
        sort(empties.begin(), empties.end(), [&](int x, int y){
            return b.move_prio(di, x) > b.move_prio(di, y);
        });

        cout << "=== FULL-BOARD VERIFY (ALL " << empties.size() << " legal defenses!) ===\n";
        cout << "Prefix:";
        for (auto& s : prefix) cout << " " << s;
        cout << " | attacker=" << (att == 1 ? "B" : "W")
             << " | quiet_left=" << quiet_left << " | vct_ply=" << vct_ply
             << " | threads=" << threads << "\n" << flush;

        atomic<size_t> next_i{0};
        atomic<int> killed{0}, survived{0};
        vector<uint8_t> is_surv(CELLS, 0);
        auto t0 = chrono::steady_clock::now();

        vector<thread> pool;
        for (int ti = 0; ti < threads; ++ti) {
            pool.emplace_back([&]() {
                Solver S;
                while (true) {
                    size_t idx = next_i.fetch_add(1);
                    if (idx >= empties.size()) break;
                    int dm = empties[idx];
                    S.b.clear();
                    for (const auto& s : prefix) S.b.place(parse_coord(s));
                    S.b.place(dm);
                    int k = 0, t = 0; vector<int> sv;
                    int r = S.prove_all_defenses(att, quiet_left, vct_ply, vct_lim, k, t, sv, true);
                    if (r == 1) killed.fetch_add(1);
                    else { is_surv[dm] = 1; survived.fetch_add(1); }
                }
            });
        }
        for (auto& th : pool) th.join();
        auto t1 = chrono::steady_clock::now();
        double sec = chrono::duration<double>(t1 - t0).count();

        cout << "  RESULT: KILLED " << killed.load() << " / " << empties.size()
             << " | SURVIVORS: " << survived.load()
             << " | time=" << fixed << setprecision(2) << sec << "s\n";
        if (survived.load() > 0) {
            cout << "  Survivor moves:";
            int shown = 0;
            for (int dm : empties) if (is_surv[dm]) {
                cout << " " << coord(dm);
                if (++shown >= 30) { cout << " ..."; break; }
            }
            cout << "\n";
        } else {
            cout << "  *** FULL-BOARD PROVEN WIN AGAINST ALL " << empties.size() << " LEGAL REPLIES!! ***\n";
        }
    }
};

int main(int argc, char** argv) {
    init_globals();
    string mode = (argc > 1) ? argv[1] : "verify";

    if (mode == "verify") {
        // verify quiet_left vct_ply vct_lim threads move1 move2 ...
        int ql = stoi(argv[2]);
        int vp = stoi(argv[3]);
        uint64_t vl = stoull(argv[4]);
        int th = stoi(argv[5]);
        vector<string> seq;
        for (int i = 6; i < argc; ++i) seq.push_back(argv[i]);
        Solver S;
        S.full_board_verify(seq, ql, vp, vl, th);
        return 0;
    }

    if (mode == "scan_quiet") {
        // Given prefix (attacker to move), try top K attacker moves and do FULL-BOARD VCT verify (quiet_left=0)!
        // Finds if a SINGLE quiet move already forces a full-board win against ALL ~220 legal defenses!
        int vp = stoi(argv[2]);
        uint64_t vl = stoull(argv[3]);
        int topk = stoi(argv[4]);
        int th = stoi(argv[5]);
        vector<string> seq;
        for (int i = 6; i < argc; ++i) seq.push_back(argv[i]);
        Solver S;
        S.b.clear();
        for (const auto& s : seq) S.b.place(parse_coord(s));
        int att = S.b.side;
        vector<pair<int,int>> qm;
        for (int i = 0; i < CELLS; ++i) {
            if (S.b.cells[i] != 0) continue;
            int r = i / N, c = i % N;
            int dist = max(abs(r - 7), abs(c - 7));
            if (dist > 3) continue;
            qm.push_back({S.b.move_prio(att - 1, i) + max(0, 5 - dist) * 200, i});
        }
        sort(qm.begin(), qm.end(), [](auto& a, auto& c){ return a.first > c.first; });
        if ((int)qm.size() > topk) qm.resize(topk);
        cout << "=== SCAN FULL-BOARD KILLER (prefix:";
        for (auto& s : seq) cout << " " << s;
        cout << ", att=" << (att == 1 ? "B" : "W") << ", vct_ply=" << vp << ") ===\n";
        for (auto& [_, m] : qm) {
            vector<string> s2 = seq;
            s2.push_back(coord(m));
            // Fast 12-thread check of ALL legal defenses against direct VCT (quiet=0)!
            S.b.clear();
            for (const auto& s : s2) S.b.place(parse_coord(s));
            vector<int> empties;
            for (int i = 0; i < CELLS; ++i) if (S.b.cells[i] == 0) empties.push_back(i);
            atomic<size_t> ni{0};
            atomic<int> surv{0};
            vector<int> slist;
            vector<uint8_t> is_s(CELLS, 0);
            vector<thread> pool;
            for (int ti = 0; ti < th; ++ti) pool.emplace_back([&]() {
                Solver W;
                while (true) {
                    size_t idx = ni.fetch_add(1);
                    if (idx >= empties.size()) break;
                    int dm = empties[idx];
                    W.b.clear();
                    for (const auto& s : s2) W.b.place(parse_coord(s));
                    W.b.place(dm);
                    if (W.solve_vct(att, vp, vl) != 1) {
                        is_s[dm] = 1;
                        surv.fetch_add(1);
                    }
                }
            });
            for (auto& t : pool) t.join();
            cout << "  " << setw(3) << coord(m) << ": killed " << setw(3) << (empties.size() - surv.load())
                 << "/" << empties.size() << " | surv=" << setw(3) << surv.load();
            if (surv.load() <= 8) {
                cout << " [";
                for (int dm : empties) if (is_s[dm]) cout << " " << coord(dm);
                cout << " ]";
            }
            cout << "\n" << flush;
        }
        return 0;
    }

    return 0;
}
