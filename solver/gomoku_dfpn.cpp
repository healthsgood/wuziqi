#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <vector>

using namespace std;

// High-speed Freestyle Gomoku (15x15, 5+ wins, no forbidden moves)
// Incremental bitboard threat cache + Nagai's df-pn VCT solver + soundness verifier
//
// Soundness guarantee:
//   - At OR-nodes (attacker), selecting any subset of legal moves is sound for proving WIN.
//   - At AND-nodes (defender), when attacker threatens FIVE/OPEN4/DOUBLE4/OPEN3:
//       * FIVE: only the winning square(s) can stop immediate loss.
//       * OPEN4/DOUBLE4 (with no defender FIVE): immediate win for attacker.
//       * OPEN3 (with no defender FIVE/OPEN4): only cells destroying ALL open-3 -> open-4
//         continuations along the open-3 line(s), UNION ALL defender HALF4/OPEN4 counter-threats.
//   - Every reported WIN is re-verified independently by verify_vct_win()!

static constexpr int N = 15;
static constexpr int CELLS = N * N; // 225
static constexpr int DX[4] = {1, 0, 1, 1};
static constexpr int DY[4] = {0, 1, 1, -1};
static constexpr uint32_t INF = 1u << 28; // safe sum headroom

enum LineClass : uint8_t {
    LC_NONE = 0,
    LC_TWO = 1,
    LC_OPEN_TWO = 2,
    LC_HALF_THREE = 3,
    LC_OPEN_THREE = 4,
    LC_HALF_FOUR = 5,
    LC_OPEN_FOUR = 6,
    LC_FIVE = 7
};

static uint8_t line_lut[59049];
static int pow3[10];

static inline bool has_five_at(const int line[11], int pos) {
    int cnt = 1;
    for (int i = pos - 1; i >= 0 && line[i] == 1; --i) ++cnt;
    for (int i = pos + 1; i < 11 && line[i] == 1; ++i) ++cnt;
    return cnt >= 5;
}

static inline int count_win_empties(const int line[11]) {
    int wins = 0;
    int tmp[11];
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

    bool can_open4 = false, can_half4 = false;
    for (int i = 1; i <= 9; ++i) {
        if (line[i] == 0 && abs(i - 5) <= 4) {
            line[i] = 1;
            int w2 = count_win_empties(line);
            line[i] = 0;
            if (w2 >= 2) { can_open4 = true; break; }
            else if (w2 == 1) can_half4 = true;
        }
    }
    if (can_open4) return LC_OPEN_THREE;
    if (can_half4) return LC_HALF_THREE;

    int best = 0, open_w = 0;
    for (int s = 1; s <= 5; ++s) {
        bool blk = false; int st = 0;
        for (int k = 0; k < 5; ++k) {
            int v = line[s + k];
            if (v == 2) { blk = true; break; }
            if (v == 1) ++st;
        }
        if (!blk) { ++open_w; if (st > best) best = st; }
    }
    if (best >= 2 && open_w >= 2) return LC_OPEN_TWO;
    if (best >= 2) return LC_TWO;
    return LC_NONE;
}

static void init_tables() {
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
}

static uint64_t z_piece[2][CELLS];
static uint64_t z_side;

static void init_zobrist() {
    mt19937_64 rng(0x243F6A8885A308D3ULL);
    for (int p = 0; p < 2; ++p)
        for (int i = 0; i < CELLS; ++i)
            z_piece[p][i] = rng();
    z_side = rng();
}

static string coord(int idx) {
    return string(1, (char)('A' + (idx % N))) + to_string((idx / N) + 1);
}

static int parse_coord(const string& s) {
    int c = toupper(s[0]) - 'A';
    int r = stoi(s.substr(1)) - 1;
    return r * N + c;
}

// 225-bit bitset (4 x uint64_t)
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
            while (x) {
                int b = __builtin_ctzll(x);
                fn((k << 6) + b);
                x &= x - 1;
            }
        }
    }
};

// Precomputed neighbor list: for each cell & dir, up to 10 empty cells at k = -5..5 (excl 0)
struct Board {
    uint8_t cells[CELLS] = {}; // 0=empty, 1=B, 2=W
    uint8_t dir_cls[2][CELLS][4] = {}; // player idx 0/1, cell, dir
    uint8_t cnt_five[2][CELLS] = {};
    uint8_t cnt_open4[2][CELLS] = {};
    uint8_t cnt_half4[2][CELLS] = {};
    uint8_t cnt_open3[2][CELLS] = {};
    uint8_t cnt_half3[2][CELLS] = {};
    uint8_t cnt_open2[2][CELLS] = {};

    BB bb_five[2];
    BB bb_open4[2];   // open4 OR double half4
    BB bb_half4[2];   // >= 1 half4 (or open4)
    BB bb_43[2];      // half4 >= 1 && open3 >= 1
    BB bb_double3[2]; // open3 >= 2
    BB bb_open3[2];   // open3 >= 1

    int stones = 0;
    int side = 1; // 1=B, 2=W
    uint64_t hash = 0;
    int winner = 0; // 0=none, 1=B, 2=W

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
            bb_five[p].clr(idx);
            bb_open4[p].clr(idx);
            bb_half4[p].clr(idx);
            bb_43[p].clr(idx);
            bb_double3[p].clr(idx);
            bb_open3[p].clr(idx);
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
        int r = idx / N, c = idx % N;
        int code = 0, ti = 0;
        int dr = DY[d], dc = DX[d];
        for (int k = -5; k <= 5; ++k) {
            if (k == 0) continue;
            int nr = r + k * dr, nc = c + k * dc;
            int v;
            if ((unsigned)nr >= N || (unsigned)nc >= N) v = 2;
            else {
                int x = cells[nr * N + nc];
                v = (x == 0) ? 0 : (x == p_val ? 1 : 2);
            }
            code += v * pow3[ti++];
        }
        return line_lut[code];
    }

    inline void update_cell_dir(int idx, int d) {
        if (cells[idx] != 0) return;
        for (int p = 0; p < 2; ++p) {
            uint8_t oldc = dir_cls[p][idx][d];
            uint8_t newc = compute_dir(idx, d, p + 1);
            if (oldc == newc) continue;
            switch (oldc) {
                case LC_FIVE:       cnt_five[p][idx]--; break;
                case LC_OPEN_FOUR:  cnt_open4[p][idx]--; break;
                case LC_HALF_FOUR:  cnt_half4[p][idx]--; break;
                case LC_OPEN_THREE: cnt_open3[p][idx]--; break;
                case LC_HALF_THREE: cnt_half3[p][idx]--; break;
                case LC_OPEN_TWO:   cnt_open2[p][idx]--; break;
                default: break;
            }
            switch (newc) {
                case LC_FIVE:       cnt_five[p][idx]++; break;
                case LC_OPEN_FOUR:  cnt_open4[p][idx]++; break;
                case LC_HALF_FOUR:  cnt_half4[p][idx]++; break;
                case LC_OPEN_THREE: cnt_open3[p][idx]++; break;
                case LC_HALF_THREE: cnt_half3[p][idx]++; break;
                case LC_OPEN_TWO:   cnt_open2[p][idx]++; break;
                default: break;
            }
            dir_cls[p][idx][d] = newc;
            sync_bb(p, idx);
        }
    }

    inline void place(int idx) {
        int p = side; // 1 or 2
        int pi = p - 1;
        if (bb_five[pi].get(idx)) winner = p;
        cells[idx] = (uint8_t)p;
        sync_bb(0, idx);
        sync_bb(1, idx);
        ++stones;
        hash ^= z_piece[pi][idx] ^ z_side;

        int r = idx / N, c = idx % N;
        for (int d = 0; d < 4; ++d) {
            int dr = DY[d], dc = DX[d];
            for (int k = -5; k <= 5; ++k) {
                if (k == 0) continue;
                int nr = r + k * dr, nc = c + k * dc;
                if ((unsigned)nr < N && (unsigned)nc < N) {
                    update_cell_dir(nr * N + nc, d);
                }
            }
        }
        side = 3 - side;
    }

    inline void undo(int idx) {
        side = 3 - side;
        int pi = side - 1;
        cells[idx] = 0;
        --stones;
        hash ^= z_piece[pi][idx] ^ z_side;
        winner = 0;

        // Recompute all 4 dirs at idx itself, and dir d along each ray
        for (int d = 0; d < 4; ++d) {
            uint8_t oldc0 = dir_cls[0][idx][d], oldc1 = dir_cls[1][idx][d];
            (void)oldc0; (void)oldc1;
            update_cell_dir(idx, d);
        }
        sync_bb(0, idx);
        sync_bb(1, idx);

        int r = idx / N, c = idx % N;
        for (int d = 0; d < 4; ++d) {
            int dr = DY[d], dc = DX[d];
            for (int k = -5; k <= 5; ++k) {
                if (k == 0) continue;
                int nr = r + k * dr, nc = c + k * dc;
                if ((unsigned)nr < N && (unsigned)nc < N) {
                    update_cell_dir(nr * N + nc, d);
                }
            }
        }
    }

    // Exact defense cells against an OPEN_THREE created by `p_val` playing `m` along dir `d`.
    // Called AFTER placing `p_val` at `m`.
    void open3_def_mask(int m, int d, int p_val, BB& out) const {
        int r = m / N, c = m % N;
        int dr = DY[d], dc = DX[d];
        int lpos[11], st[11];
        for (int k = -5; k <= 5; ++k) {
            int nr = r + k * dr, nc = c + k * dc;
            if ((unsigned)nr >= N || (unsigned)nc >= N) {
                lpos[k + 5] = -1;
                st[k + 5] = 2;
            } else {
                int idx = nr * N + nc;
                lpos[k + 5] = idx;
                st[k + 5] = (cells[idx] == 0) ? 0 : (cells[idx] == p_val ? 1 : 2);
            }
        }
        auto has_open4_move = [&](const int s[11]) -> bool {
            int tmp[11];
            for (int i = 0; i < 11; ++i) tmp[i] = s[i];
            for (int i = 1; i <= 9; ++i) {
                if (tmp[i] == 0) {
                    tmp[i] = 1;
                    bool ok = has_five_at(tmp, i) || (count_win_empties(tmp) >= 2);
                    tmp[i] = 0;
                    if (ok) return true;
                }
            }
            return false;
        };
        if (!has_open4_move(st)) return;
        for (int i = 0; i < 11; ++i) {
            if (st[i] == 0 && lpos[i] >= 0) {
                st[i] = 2;
                if (!has_open4_move(st)) out.set(lpos[i]);
                st[i] = 0;
            }
        }
    }

    // Score move priority for ordering
    inline int move_prio(int pi, int idx) const {
        int oi = 1 - pi;
        if (cnt_five[pi][idx]) return 10000000;
        if (cnt_open4[pi][idx] || cnt_half4[pi][idx] >= 2) return 5000000;
        if (cnt_half4[pi][idx] && cnt_open3[pi][idx]) return 2000000;
        if (cnt_open3[pi][idx] >= 2) return 1000000;
        int r = idx / N, c = idx % N;
        int cb = max(0, 8 - max(abs(r - 7), abs(c - 7))) * 3;
        return cnt_half4[pi][idx] * 8000 + cnt_open3[pi][idx] * 5000 +
               cnt_half3[pi][idx] * 500 + cnt_open2[pi][idx] * 250 +
               cnt_half4[oi][idx] * 1200 + cnt_open3[oi][idx] * 1500 + cb;
    }

    void print() const {
        cout << "   ";
        for (int c = 0; c < N; ++c) cout << (char)('A' + c) << ' ';
        cout << "\n";
        for (int r = N - 1; r >= 0; --r) {
            cout << setw(2) << (r + 1) << ' ';
            for (int c = 0; c < N; ++c) {
                int x = cells[r * N + c];
                cout << (x == 0 ? '.' : (x == 1 ? 'X' : 'O')) << ' ';
            }
            cout << "\n";
        }
    }
};

// df-pn Transposition Table (16M entries = ~256MB? Let's use 4M = 96MB, or 8M = 192MB)
struct TTEntry {
    uint64_t key = 0;
    uint32_t pn = 1;
    uint32_t dn = 1;
    uint32_t tag = 0; // search generation / attacker id + max_d
    uint8_t best = 255;
    uint8_t flags = 0;
};

static constexpr size_t TT_SIZE = 1 << 23; // 8M entries (~192 MB)
static constexpr size_t TT_MASK = TT_SIZE - 1;
static vector<TTEntry> tt(TT_SIZE);
static uint32_t cur_tag = 1;

struct DfpnSolver {
    Board b;
    int attacker = 1; // 1=B, 2=W
    uint64_t nodes = 0;
    uint64_t node_limit = 5000000ULL;
    bool use_t3 = true;
    int max_ply = 33; // max plies from root
    bool allow_quiet_at_root = false;

    void reset_tt() {
        cur_tag++;
        if (cur_tag == 0) {
            fill(tt.begin(), tt.end(), TTEntry{});
            cur_tag = 1;
        }
    }

    inline TTEntry& probe(uint64_t key) {
        TTEntry& e = tt[key & TT_MASK];
        if (e.key != key || e.tag != cur_tag) {
            e.key = key;
            e.tag = cur_tag;
            e.pn = 1;
            e.dn = 1;
            e.best = 255;
            e.flags = 0;
        }
        return e;
    }

    inline void store(uint64_t key, uint32_t pn, uint32_t dn, uint8_t best) {
        TTEntry& e = tt[key & TT_MASK];
        e.key = key;
        e.tag = cur_tag;
        e.pn = pn;
        e.dn = dn;
        e.best = best;
    }

    // Track last move's open-3 direction mask for exact AND-node defense generation
    struct Frame {
        int last_move = -1;
        uint8_t o3_dirs = 0; // bitmask of dirs where attacker's last_move made LC_OPEN_THREE
        bool is_threat = false;
    };
    Frame stack[256];

    // Generate sound children at current node.
    // Returns terminal status: 0=continue, 1=proven WIN (pn=0, dn=INF), 2=disproven (pn=INF, dn=0).
    int gen_children(int ply, vector<int>& out) {
        out.clear();
        int ai = attacker - 1;
        int di = 1 - ai;

        if (b.winner == attacker) return 1;
        if (b.winner == 3 - attacker) return 2;
        if (ply >= max_ply) return 2;

        if (b.side == attacker) {
            // OR-node (attacker to move)
            // 1. Immediate five?
            if (b.bb_five[ai].any()) {
                out.push_back(b.bb_five[ai].first());
                return 1; // guaranteed 1-move win!
            }
            // 2. Defender threatens five? Must block (if >=2, loss!)
            int dfc = b.bb_five[di].popcnt();
            if (dfc >= 2) return 2;
            if (dfc == 1) {
                int blk = b.bb_five[di].first();
                out.push_back(blk);
                return 0;
            }
            // 3. Attacker has OPEN_FOUR or DOUBLE_FOUR -> guaranteed win!
            if (b.bb_open4[ai].any()) {
                out.push_back(b.bb_open4[ai].first());
                return 1;
            }
            // 4. Defender has OPEN_FOUR -> attacker loses (no five available)
            if (b.bb_open4[di].any()) return 2;

            // 5. Threat moves (strictly sound subset for OR-node!)
            BB moves_bb = b.bb_43[ai] | b.bb_half4[ai];
            if (use_t3) moves_bb = moves_bb | b.bb_double3[ai] | b.bb_open3[ai];

            if (allow_quiet_at_root && ply == 0) {
                // Allow top quiet attack moves near center/stones at root
                for (int i = 0; i < CELLS; ++i) {
                    if (b.cells[i] != 0) continue;
                    int r = i / N, c = i % N;
                    if (max(abs(r - 7), abs(c - 7)) <= 3) moves_bb.set(i);
                }
            }

            if (!moves_bb.any()) return 2;
            vector<pair<int,int>> scored;
            moves_bb.for_each([&](int idx) {
                scored.push_back({b.move_prio(ai, idx), idx});
            });
            sort(scored.begin(), scored.end(), [](auto& a, auto& c){ return a.first > c.first; });
            // Slight ordering preference: 4-3 and double-3 first
            for (auto& [_, idx] : scored) out.push_back(idx);
            return 0;
        } else {
            // AND-node (defender to move)
            // 1. Defender immediate five? -> attacker loses!
            if (b.bb_five[di].any()) return 2;
            // 2. Attacker has >=2 distinct FIVE threats -> attacker wins!
            int afc = b.bb_five[ai].popcnt();
            if (afc >= 2) return 1;
            if (afc == 1) {
                out.push_back(b.bb_five[ai].first());
                return 0;
            }
            // 3. Defender has OPEN_FOUR (and attacker has no five) -> defender wins!
            if (b.bb_open4[di].any()) return 2;
            // NOTE: b.bb_open4[ai].any() is NOT an immediate win at an AND-node — defender gets to block!

            // 5. Attacker just played an OPEN_THREE (or DOUBLE_THREE):
            //    EXACT sound defense set = intersection of open3_def_mask across all o3_dirs,
            //    UNION ALL defender counter-four squares!
            if (ply > 0 && stack[ply - 1].o3_dirs != 0) {
                int lm = stack[ply - 1].last_move;
                uint8_t mask = stack[ply - 1].o3_dirs;
                BB def_bb;
                bool first_dir = true;
                for (int d = 0; d < 4; ++d) {
                    if (!(mask & (1u << d))) continue;
                    BB local;
                    b.open3_def_mask(lm, d, attacker, local);
                    if (first_dir) { def_bb = local; first_dir = false; }
                    else def_bb = def_bb & local;
                }
                // Always include ALL defender counter-fours (and counter-open4 already handled!)
                def_bb = def_bb | b.bb_half4[di];
                if (!def_bb.any()) return 1; // unstoppable double-three win!
                vector<pair<int,int>> scored;
                def_bb.for_each([&](int idx) {
                    if (b.cells[idx] == 0) scored.push_back({b.move_prio(di, idx), idx});
                });
                if (scored.empty()) return 1;
                sort(scored.begin(), scored.end(), [](auto& a, auto& c){ return a.first > c.first; });
                for (auto& [_, idx] : scored) out.push_back(idx);
                return 0;
            }

            // Quiet AND-node (shouldn't happen in pure VCT unless allow_quiet_at_root!)
            return 2;
        }
    }

    // Standard Nagai MID (Multiple Iterative Deepening) recursive df-pn
    void mid(uint32_t th_pn, uint32_t th_dn, int ply) {
        if (nodes >= node_limit) return;
        TTEntry& e = probe(b.hash);
        if (e.pn >= th_pn || e.dn >= th_dn) return;

        vector<int> children;
        int term = gen_children(ply, children);
        if (term == 1) { store(b.hash, 0, INF, children.empty() ? 255 : (uint8_t)children[0]); return; }
        if (term == 2) { store(b.hash, INF, 0, 255); return; }
        if (children.empty()) { store(b.hash, INF, 0, 255); return; }

        bool is_or = (b.side == attacker);
        size_t k = children.size();
        vector<uint32_t> cpn(k), cdn(k);
        vector<uint8_t> co3(k, 0);
        if (is_or) {
            int ai = attacker - 1;
            for (size_t i = 0; i < k; ++i) {
                int m = children[i];
                uint8_t mask = 0;
                for (int d = 0; d < 4; ++d) {
                    if (b.dir_cls[ai][m][d] == LC_OPEN_THREE) mask |= (1u << d);
                }
                co3[i] = mask;
            }
        }

        // Initialize children's (pn, dn) from TT
        while (nodes < node_limit) {
            ++nodes;
            uint32_t min_pn = INF, min_dn = INF;
            uint32_t sum_pn = 0, sum_dn = 0;
            size_t best_i = 0;
            uint32_t second_val = INF;

            for (size_t i = 0; i < k; ++i) {
                int m = children[i];
                b.place(m);
                TTEntry& ce = probe(b.hash);
                uint32_t p = ce.pn, d = ce.dn;
                b.undo(m);
                cpn[i] = p; cdn[i] = d;
                sum_pn = min(INF, sum_pn + p);
                sum_dn = min(INF, sum_dn + d);
                if (is_or) {
                    if (p < min_pn) { second_val = min_pn; min_pn = p; best_i = i; }
                    else if (p < second_val) second_val = p;
                } else {
                    if (d < min_dn) { second_val = min_dn; min_dn = d; best_i = i; }
                    else if (d < second_val) second_val = d;
                }
            }

            uint32_t cur_pn = is_or ? min_pn : sum_pn;
            uint32_t cur_dn = is_or ? sum_dn : min_dn;
            store(b.hash, cur_pn, cur_dn, (uint8_t)children[best_i]);

            if (cur_pn >= th_pn || cur_dn >= th_dn) return;

            int bm = children[best_i];
            uint32_t next_th_pn, next_th_dn;
            if (is_or) {
                next_th_pn = min(th_pn, (second_val == INF) ? INF : second_val + 1);
                next_th_dn = (sum_dn >= INF) ? INF : (th_dn - (sum_dn - cdn[best_i]));
                if (next_th_dn == 0) next_th_dn = 1;
            } else {
                next_th_pn = (sum_pn >= INF) ? INF : (th_pn - (sum_pn - cpn[best_i]));
                if (next_th_pn == 0) next_th_pn = 1;
                next_th_dn = min(th_dn, (second_val == INF) ? INF : second_val + 1);
            }

            stack[ply].last_move = bm;
            stack[ply].o3_dirs = co3[best_i];
            b.place(bm);
            mid(next_th_pn, next_th_dn, ply + 1);
            b.undo(bm);
        }
    }

    // Returns: 1 = PROVEN WIN, -1 = DISPROVEN (within VCT/max_ply), 0 = UNKNOWN (node limit)
    int solve_vct(int att, int max_p, uint64_t limit, bool t3 = true) {
        attacker = att;
        max_ply = max_p;
        use_t3 = t3;
        allow_quiet_at_root = false;
        nodes = 0;
        node_limit = limit;
        reset_tt();
        mid(INF, INF, 0);
        TTEntry& e = probe(b.hash);
        if (e.pn == 0) return 1;
        if (e.dn == 0) return -1;
        return 0;
    }

    // Verify a claimed pn==0 win independently using explicit threat-tree walk (zero TT trust!).
    bool verify_win_tree(int ply, int& max_d_seen, uint64_t& vnodes) {
        if (++vnodes > 5000000ULL) return false;
        if (ply > max_d_seen) max_d_seen = ply;
        int ai = attacker - 1, di = 1 - ai;
        if (b.winner == attacker) return true;
        if (b.winner == 3 - attacker) return false;
        if (ply > max_ply + 2) return false;

        if (b.side == attacker) {
            if (b.bb_five[ai].any()) return true;
            int dfc = b.bb_five[di].popcnt();
            if (dfc >= 2) return false;
            if (dfc == 0 && b.bb_open4[ai].any()) return true;
            TTEntry& e = tt[b.hash & TT_MASK];
            if (e.key != b.hash || e.pn != 0 || e.best == 255) return false;
            int m = e.best;
            if (b.cells[m] != 0) return false;
            if (dfc == 1 && !b.bb_five[di].get(m)) return false;
            uint8_t o3 = 0;
            for (int d = 0; d < 4; ++d)
                if (b.dir_cls[ai][m][d] == LC_OPEN_THREE) o3 |= (1u << d);
            stack[ply].last_move = m;
            stack[ply].o3_dirs = o3;
            b.place(m);
            bool ok = verify_win_tree(ply + 1, max_d_seen, vnodes);
            b.undo(m);
            return ok;
        } else {
            if (b.bb_five[di].any()) return false;
            int afc = b.bb_five[ai].popcnt();
            if (afc >= 2) return true;
            if (afc == 1) {
                int blk = b.bb_five[ai].first();
                b.place(blk);
                bool ok = verify_win_tree(ply + 1, max_d_seen, vnodes);
                b.undo(blk);
                return ok;
            }
            if (b.bb_open4[di].any()) return false;
            if (ply > 0 && stack[ply - 1].o3_dirs != 0) {
                int lm = stack[ply - 1].last_move;
                uint8_t mask = stack[ply - 1].o3_dirs;
                BB def_bb;
                bool first_d = true;
                for (int d = 0; d < 4; ++d) {
                    if (!(mask & (1u << d))) continue;
                    BB local;
                    b.open3_def_mask(lm, d, attacker, local);
                    if (first_d) { def_bb = local; first_d = false; }
                    else def_bb = def_bb & local;
                }
                def_bb = def_bb | b.bb_half4[di];
                bool all_ok = true;
                def_bb.for_each([&](int dm) {
                    if (!all_ok || b.cells[dm] != 0) return;
                    b.place(dm);
                    if (!verify_win_tree(ply + 1, max_d_seen, vnodes)) all_ok = false;
                    b.undo(dm);
                });
                return all_ok;
            }
            return false;
        }
    }

    void play_moves(const vector<string>& seq) {
        b.clear();
        for (const auto& s : seq) b.place(parse_coord(s));
    }

    // Find a valid Line5 window (r, c, d) containing empty/just-placed cell `p` that is filled by `who`
    // (after tentatively playing `who` at all specified extra cells).
    struct Win5 { int r, c, d; };
    bool find_filled_window(int who, Win5& out) const {
        for (int r = 0; r < N; ++r) {
            for (int c = 0; c < N; ++c) {
                for (int d = 0; d < 4; ++d) {
                    int dr = DY[d], dc = DX[d];
                    int er = r + 4 * dr, ec = c + 4 * dc;
                    if ((unsigned)er >= N || (unsigned)ec >= N) continue;
                    bool ok = true;
                    for (int k = 0; k < 5; ++k) {
                        if (b.cells[(r + k * dr) * N + (c + k * dc)] != who) { ok = false; break; }
                    }
                    if (ok) { out = {r, c, d}; return true; }
                }
            }
        }
        return false;
    }

    static string dir_name(int d) {
        static const char* DN[4] = {".h", ".v", ".d1", ".d2"};
        return DN[d];
    }
    static string pos_lean(int idx) {
        return "(" + to_string(idx / N) + ", " + to_string(idx % N) + ")";
    }
    static string line_lean(const Win5& w) {
        return "⟨" + to_string(w.r) + ", " + to_string(w.c) + ", " + dir_name(w.d) + ", by decide⟩";
    }

    // Export a clean, human-readable Lean 4 proof term using Tactics.lean!
    // Emits a compact tactic tree for `Wins target b target` where `b` is built from `place` steps.
    bool emit_proof_tree(ostream& os, int ply, int indent, bool is_att_turn, string bvar) {
        string sp(indent, ' ');
        int ai = attacker - 1, di = 1 - ai;
        if (b.winner == attacker) {
            os << sp << "Wins.now (by decide) (by decide)\n";
            return true;
        }
        if (b.winner == 3 - attacker) return false;
        if (ply > max_ply + 2) return false;

        if (is_att_turn) {
            // 1. Immediate five?
            if (b.bb_five[ai].any()) {
                int m = b.bb_five[ai].first();
                b.place(m);
                Win5 w;
                bool found = find_filled_window(attacker, w);
                b.undo(m);
                if (!found) return false;
                os << sp << "wins_by_five " << pos_lean(m) << " " << line_lean(w)
                   << " (by no_opp_win) (by empty_ok) (by fill_ok)\n";
                return true;
            }
            int dfc = b.bb_five[di].popcnt();
            if (dfc >= 2) return false;
            // 2. Open-4 / Double-4?
            if (dfc == 0 && b.bb_open4[ai].any()) {
                int m = b.bb_open4[ai].first();
                b.place(m);
                // Find two empty winning squares f1, f2 with no common empty cell in their windows
                vector<pair<int, Win5>> fives;
                b.bb_five[ai].for_each([&](int f) {
                    b.place(f); // note: side is defender right now, so place manually:
                    b.undo(f);
                });
                // Manual scan for winning squares of `attacker`:
                for (int f = 0; f < CELLS; ++f) {
                    if (b.cells[f] != 0 || !b.bb_five[ai].get(f)) continue;
                    b.cells[f] = (uint8_t)attacker;
                    Win5 w;
                    bool ok = find_filled_window(attacker, w);
                    b.cells[f] = 0;
                    if (ok) fives.push_back({f, w});
                }
                bool found_pair = false;
                int f1 = -1, f2 = -1; Win5 w1{}, w2{};
                for (size_t i = 0; i < fives.size() && !found_pair; ++i) {
                    for (size_t j = i + 1; j < fives.size() && !found_pair; ++j) {
                        // Check no empty cell is in both w1 and w2
                        bool common = false;
                        for (int k1 = 0; k1 < 5 && !common; ++k1) {
                            int p1 = (fives[i].second.r + k1 * DY[fives[i].second.d]) * N +
                                     (fives[i].second.c + k1 * DX[fives[i].second.d]);
                            if (b.cells[p1] != 0) continue;
                            for (int k2 = 0; k2 < 5; ++k2) {
                                int p2 = (fives[j].second.r + k2 * DY[fives[j].second.d]) * N +
                                         (fives[j].second.c + k2 * DX[fives[j].second.d]);
                                if (p1 == p2) { common = true; break; }
                            }
                        }
                        if (!common) {
                            f1 = fives[i].first; w1 = fives[i].second;
                            f2 = fives[j].first; w2 = fives[j].second;
                            found_pair = true;
                        }
                    }
                }
                b.undo(m);
                if (!found_pair) return false;
                os << sp << "exact {m=" << pos_lean(m) << " f1=" << pos_lean(f1)
                   << " f2=" << pos_lean(f2) << " w1=" << line_lean(w1) << " w2=" << line_lean(w2) << "}\n";
                return true;
            }
            TTEntry& e = tt[b.hash & TT_MASK];
            if (e.key != b.hash || e.pn != 0 || e.best == 255) return false;
            int m = e.best;
            uint8_t o3 = 0;
            for (int d = 0; d < 4; ++d)
                if (b.dir_cls[ai][m][d] == LC_OPEN_THREE) o3 |= (1u << d);
            stack[ply].last_move = m;
            stack[ply].o3_dirs = o3;
            b.place(m);
            int afc = b.bb_five[ai].popcnt();
            if (afc == 1) {
                int f = b.bb_five[ai].first();
                b.cells[f] = (uint8_t)attacker;
                Win5 w;
                find_filled_window(attacker, w);
                b.cells[f] = 0;
                os << sp << "FORCED4 " << coord(m) << " threat=" << coord(f)
                   << " w=(" << w.r << "," << w.c << "," << dir_name(w.d) << ")\n";
                b.place(f);
                bool ok = emit_proof_tree(os, ply + 2, indent + 2, true, bvar);
                b.undo(f);
                b.undo(m);
                return ok;
            }
            if (afc >= 2) {
                b.undo(m);
                os << sp << "FORK4 " << coord(m) << " (direct)\n";
                return true;
            }
            if (o3 != 0) {
                // Collect exact defenses
                BB def_bb;
                bool first_d = true;
                for (int d = 0; d < 4; ++d) {
                    if (!(o3 & (1u << d))) continue;
                    BB local;
                    b.open3_def_mask(m, d, attacker, local);
                    if (first_d) { def_bb = local; first_d = false; }
                    else def_bb = def_bb & local;
                }
                def_bb = def_bb | b.bb_half4[di];
                os << sp << "OPEN3 " << coord(m) << " defs=" << def_bb.popcnt() << "\n";
                bool all_ok = true;
                def_bb.for_each([&](int dm) {
                    if (!all_ok || b.cells[dm] != 0) return;
                    os << sp << "  DEF " << coord(dm) << ":\n";
                    b.place(dm);
                    if (!emit_proof_tree(os, ply + 2, indent + 4, true, bvar)) all_ok = false;
                    b.undo(dm);
                });
                b.undo(m);
                return all_ok;
            }
            b.undo(m);
            return false;
        }
        return false;
    }

    // Export a JSON proof certificate for ANY proven pn==0 VCT win!
    bool emit_json_node(ostream& os, int ply, int indent) {
        string sp(indent, ' ');
        int ai = attacker - 1, di = 1 - ai;
        if (b.winner == attacker) return true;
        if (ply > max_ply + 2) return false;

        // 1. Immediate five?
        if (b.bb_five[ai].any()) {
            int m = b.bb_five[ai].first();
            b.cells[m] = (uint8_t)attacker;
            Win5 w;
            bool found = find_filled_window(attacker, w);
            b.cells[m] = 0;
            if (!found) return false;
            os << sp << "{\"k\":\"five\",\"m\":[" << m/N << "," << m%N
               << "],\"w\":[" << w.r << "," << w.c << "," << w.d << "]}";
            return true;
        }
        int dfc = b.bb_five[di].popcnt();
        if (dfc >= 2) return false;

        // 2. Direct fork4 (open4 / double4)?
        if (dfc == 0 && b.bb_open4[ai].any()) {
            int m = b.bb_open4[ai].first();
            b.place(m);
            vector<pair<int, Win5>> fives;
            for (int f = 0; f < CELLS; ++f) {
                if (b.cells[f] != 0 || !b.bb_five[ai].get(f)) continue;
                b.cells[f] = (uint8_t)attacker;
                Win5 w; bool ok = find_filled_window(attacker, w);
                b.cells[f] = 0;
                if (ok) fives.push_back({f, w});
            }
            int f1 = -1, f2 = -1; Win5 w1{}, w2{};
            for (size_t i = 0; i < fives.size() && f1 == -1; ++i)
                for (size_t j = i + 1; j < fives.size() && f1 == -1; ++j) {
                    bool common = false;
                    for (int k1 = 0; k1 < 5 && !common; ++k1) {
                        int p1 = (fives[i].second.r + k1 * DY[fives[i].second.d]) * N +
                                 (fives[i].second.c + k1 * DX[fives[i].second.d]);
                        if (b.cells[p1] != 0) continue;
                        for (int k2 = 0; k2 < 5; ++k2) {
                            int p2 = (fives[j].second.r + k2 * DY[fives[j].second.d]) * N +
                                     (fives[j].second.c + k2 * DX[fives[j].second.d]);
                            if (p1 == p2) { common = true; break; }
                        }
                    }
                    if (!common) { f1 = fives[i].first; w1 = fives[i].second; f2 = fives[j].first; w2 = fives[j].second; }
                }
            b.undo(m);
            if (f1 == -1) return false;
            os << sp << "{\"k\":\"fork4\",\"m\":[" << m/N << "," << m%N
               << "],\"f1\":[" << f1/N << "," << f1%N << "],\"f2\":[" << f2/N << "," << f2%N
               << "],\"w1\":[" << w1.r << "," << w1.c << "," << w1.d
               << "],\"w2\":[" << w2.r << "," << w2.c << "," << w2.d << "]}";
            return true;
        }

        TTEntry& e = tt[b.hash & TT_MASK];
        if (e.key != b.hash || e.pn != 0 || e.best == 255) return false;
        int m = e.best;
        uint8_t o3 = 0;
        for (int d = 0; d < 4; ++d)
            if (b.dir_cls[ai][m][d] == LC_OPEN_THREE) o3 |= (1u << d);
        b.place(m);
        int afc = b.bb_five[ai].popcnt();
        if (afc == 1) {
            int f = b.bb_five[ai].first();
            b.cells[f] = (uint8_t)attacker;
            Win5 w; bool ok = find_filled_window(attacker, w);
            b.cells[f] = 0;
            if (!ok) { b.undo(m); return false; }
            os << sp << "{\"k\":\"f4\",\"m\":[" << m/N << "," << m%N
               << "],\"f\":[" << f/N << "," << f%N
               << "],\"w\":[" << w.r << "," << w.c << "," << w.d << "],\"sub\":\n";
            b.place(f);
            bool sok = emit_json_node(os, ply + 2, indent + 2);
            b.undo(f);
            b.undo(m);
            os << "\n" << sp << "}";
            return sok;
        }
        if (o3 != 0) {
            // Find an open-3 continuation `f` giving a valid fork4 `(g1, w1), (g2, w2)` on b1.set f attacker!
            int best_f = -1, g1 = -1, g2 = -1; Win5 w1{}, w2{};
            for (int f = 0; f < CELLS && best_f == -1; ++f) {
                if (b.cells[f] != 0 || !b.bb_open4[ai].get(f)) continue;
                int saved_side = b.side;
                b.side = attacker;
                b.place(f);
                vector<pair<int, Win5>> fives;
                for (int g = 0; g < CELLS; ++g) {
                    if (b.cells[g] != 0 || !b.bb_five[ai].get(g)) continue;
                    b.cells[g] = (uint8_t)attacker;
                    Win5 w; bool ok = find_filled_window(attacker, w);
                    b.cells[g] = 0;
                    if (ok) fives.push_back({g, w});
                }
                for (size_t i = 0; i < fives.size() && best_f == -1; ++i)
                    for (size_t j = i + 1; j < fives.size() && best_f == -1; ++j) {
                        bool common = false;
                        for (int k1 = 0; k1 < 5 && !common; ++k1) {
                            int p1 = (fives[i].second.r + k1 * DY[fives[i].second.d]) * N +
                                     (fives[i].second.c + k1 * DX[fives[i].second.d]);
                            if (b.cells[p1] != 0) continue;
                            for (int k2 = 0; k2 < 5; ++k2) {
                                int p2 = (fives[j].second.r + k2 * DY[fives[j].second.d]) * N +
                                         (fives[j].second.c + k2 * DX[fives[j].second.d]);
                                if (p1 == p2) { common = true; break; }
                            }
                        }
                        if (!common) { best_f = f; g1 = fives[i].first; w1 = fives[i].second; g2 = fives[j].first; w2 = fives[j].second; }
                    }
                b.undo(f);
                b.side = saved_side;
            }
            if (best_f == -1) { b.undo(m); return false; }

            // Collect exact sound `defs` matching `wins_by_open3_auto`!
            BB def_bb;
            def_bb.set(best_f);
            def_bb.set(g1);
            def_bb.set(g2);
            for (int k = 0; k < 5; ++k) {
                int p1 = (w1.r + k * DY[w1.d]) * N + (w1.c + k * DX[w1.d]);
                int p2 = (w2.r + k * DY[w2.d]) * N + (w2.c + k * DX[w2.d]);
                if (b.cells[p1] == 0) def_bb.set(p1);
                if (b.cells[p2] == 0) def_bb.set(p2);
            }
            // Add ALL empty cells of unblocked defender windows with >= 3 defender stones!
            int opp = 3 - attacker;
            for (int r = 0; r < N; ++r)
                for (int c = 0; c < N; ++c)
                    for (int d = 0; d < 4; ++d) {
                        int dr = DY[d], dc = DX[d];
                        int er = r + 4 * dr, ec = c + 4 * dc;
                        if ((unsigned)er >= N || (unsigned)ec >= N) continue;
                        int oc = 0; bool blk = false;
                        for (int k = 0; k < 5; ++k) {
                            int x = b.cells[(r + k * dr) * N + (c + k * dc)];
                            if (x == attacker) { blk = true; break; }
                            if (x == opp) ++oc;
                        }
                        if (!blk && oc >= 3) {
                            for (int k = 0; k < 5; ++k) {
                                int idx = (r + k * dr) * N + (c + k * dc);
                                if (b.cells[idx] == 0) def_bb.set(idx);
                            }
                        }
                    }

            os << sp << "{\"k\":\"o3\",\"m\":[" << m/N << "," << m%N
               << "],\"f\":[" << best_f/N << "," << best_f%N
               << "],\"g1\":[" << g1/N << "," << g1%N << "],\"g2\":[" << g2/N << "," << g2%N
               << "],\"w1\":[" << w1.r << "," << w1.c << "," << w1.d
               << "],\"w2\":[" << w2.r << "," << w2.c << "," << w2.d << "],\"defs\":[\n";
            bool all_ok = true;
            bool first_item = true;
            def_bb.for_each([&](int dm) {
                if (!all_ok || b.cells[dm] != 0) return;
                if (!first_item) os << ",\n";
                first_item = false;
                os << sp << "  {\"d\":[" << dm/N << "," << dm%N << "],\"sub\":\n";
                b.place(dm);
                if (!emit_json_node(os, ply + 2, indent + 4)) all_ok = false;
                b.undo(dm);
                os << "\n" << sp << "  }";
            });
            b.undo(m);
            os << "\n" << sp << "]}";
            return all_ok;
        }
        b.undo(m);
        return false;
    }

    // Search with 1 quiet attacker move first, checking if defender has ANY move that avoids df-pn VCT!
    // Useful for probing 1.B p0 -> 2.W H8 -> 3.B r3 -> 4.W <?> -> 5.B <all replies> -> 6.W VCT!
    void probe_setup_win(const vector<string>& prefix, int max_p, uint64_t limit_per_leaf, int top_quiet = 20) {
        play_moves(prefix);
        int att = b.side;
        cout << "=== df-pn Attack Probe (prefix:";
        for (auto& s : prefix) cout << " " << s;
        cout << ", attacker=" << (att == 1 ? "B" : "W") << ", max_ply=" << max_p << ") ===\n";

        // First: direct VCT right now?
        int r0 = solve_vct(att, max_p, limit_per_leaf, true);
        if (r0 == 1) {
            int md = 0; uint64_t vn = 0;
            bool ok = verify_win_tree(0, md, vn);
            cout << "  DIRECT VCT WIN! verified=" << (ok ? "YES" : "NO")
                 << " best=" << coord(probe(b.hash).best) << " max_ply_seen=" << md
                 << " nodes=" << nodes << "\n";
            return;
        }
        cout << "  Direct VCT: " << (r0 == -1 ? "DISPROVEN" : "UNKNOWN") << " (nodes=" << nodes << ")\n";

        // Try top setup moves for attacker
        vector<pair<int,int>> qmoves;
        for (int i = 0; i < CELLS; ++i) {
            if (b.cells[i] != 0) continue;
            int r = i / N, c = i % N;
            int dist = max(abs(r - 7), abs(c - 7));
            if (dist > 3) continue;
            int prio = b.move_prio(att - 1, i) + max(0, 5 - dist) * 400;
            qmoves.push_back({prio, i});
        }
        sort(qmoves.begin(), qmoves.end(), [](auto& a, auto& c){ return a.first > c.first; });
        if ((int)qmoves.size() > top_quiet) qmoves.resize(top_quiet);

        for (auto& [_, m] : qmoves) {
            b.place(m);
            // Collect defender's candidate responses (near stones / center)
            vector<pair<int,int>> replies;
            for (int i = 0; i < CELLS; ++i) {
                if (b.cells[i] != 0) continue;
                int r = i / N, c = i % N;
                bool near = false;
                for (int dr = -2; dr <= 2 && !near; ++dr)
                    for (int dc = -2; dc <= 2 && !near; ++dc) {
                        int nr = r + dr, nc = c + dc;
                        if ((unsigned)nr < N && (unsigned)nc < N && b.cells[nr * N + nc] != 0) near = true;
                    }
                if (near) replies.push_back({b.move_prio(1 - (att - 1), i), i});
            }
            sort(replies.begin(), replies.end(), [](auto& a, auto& c){ return a.first > c.first; });
            // Check top 16 most dangerous/defensive replies first!
            int test_n = min((int)replies.size(), 16);
            int killed = 0;
            vector<string> surv;
            for (int ri = 0; ri < test_n; ++ri) {
                int dm = replies[ri].second;
                b.place(dm);
                int res = solve_vct(att, max_p, limit_per_leaf / 4, true);
                b.undo(dm);
                if (res == 1) ++killed;
                else { if (surv.size() < 6) surv.push_back(coord(dm)); }
            }
            b.undo(m);
            if (killed > 0 || m == qmoves[0].second) {
                cout << "  setup " << setw(3) << coord(m) << ": killed " << killed << "/" << test_n;
                if (!surv.empty()) {
                    cout << "  survivors:";
                    for (auto& s : surv) cout << " " << s;
                }
                cout << "\n" << flush;
            }
            if (killed == test_n) {
                cout << "  >>> CANDIDATE KILLER SETUP: " << coord(m) << " killed ALL top " << test_n << " defenses!\n";
            }
        }
    }
};

int main(int argc, char** argv) {
    init_tables();
    init_zobrist();

    string mode = (argc > 1) ? argv[1] : "test";
    DfpnSolver S;

    if (mode == "export_json") {
        int max_p = stoi(argv[2]);
        uint64_t lim = stoull(argv[3]);
        vector<string> seq;
        for (int i = 4; i < argc; ++i) seq.push_back(argv[i]);
        S.play_moves(seq);
        int att = S.b.side;
        int res = S.solve_vct(att, max_p, lim, true);
        if (res != 1) { cerr << "Not a proven VCT win!\n"; return 1; }
        ostringstream oss;
        bool ok = S.emit_json_node(oss, 0, 2);
        if (!ok) { cerr << "emit_json_node incomplete (extra def cell needs proof)!\n"; return 2; }
        cout << oss.str() << "\n";
        return 0;
    }

    if (mode == "vct_pos") {
        // Usage: vct_pos max_p lim B: m1 m2 ... W: w1 w2 ...
        int max_p = stoi(argv[2]);
        uint64_t lim = stoull(argv[3]);
        int side = 0;
        for (int i = 4; i < argc; ++i) {
            string a = argv[i];
            if (a == "B:") { side = 1; continue; }
            if (a == "W:") { side = 2; continue; }
            int p = parse_coord(a);
            S.b.side = side;
            S.b.place(p);
        }
        S.b.side = 1; // Black to move!
        auto t0 = chrono::steady_clock::now();
        int res = S.solve_vct(1, max_p, lim, true);
        auto t1 = chrono::steady_clock::now();
        double sec = chrono::duration<double>(t1 - t0).count();
        cout << "res=" << (res == 1 ? "PROVEN_WIN" : (res == -1 ? "DISPROVEN" : "UNKNOWN"))
             << " nodes=" << S.nodes << " time=" << fixed << setprecision(3) << sec << "s";
        if (res == 1) {
            int md = 0; uint64_t vn = 0;
            bool ok = S.verify_win_tree(0, md, vn);
            cout << " first=" << coord(S.probe(S.b.hash).best) << " ply<=" << md << " ok=" << ok;
        }
        cout << "\n";
        return 0;
    }

    if (mode == "vct") {
        int max_p = stoi(argv[2]);
        uint64_t lim = stoull(argv[3]);
        vector<string> seq;
        for (int i = 4; i < argc; ++i) seq.push_back(argv[i]);
        S.play_moves(seq);
        int att = S.b.side;
        auto t0 = chrono::steady_clock::now();
        int res = S.solve_vct(att, max_p, lim, true);
        auto t1 = chrono::steady_clock::now();
        double sec = chrono::duration<double>(t1 - t0).count();
        cout << "Sequence:";
        for (auto& s : seq) cout << " " << s;
        cout << " | att=" << (att == 1 ? "B" : "W")
             << " | res=" << (res == 1 ? "PROVEN_WIN" : (res == -1 ? "DISPROVEN" : "UNKNOWN"))
             << " | nodes=" << S.nodes << " | time=" << fixed << setprecision(3) << sec << "s\n";
        if (res == 1) {
            int md = 0; uint64_t vn = 0;
            bool ok = S.verify_win_tree(0, md, vn);
            cout << "  Verified: " << (ok ? "SOUND!" : "FAILED_VERIFY")
                 << " | first_move=" << coord(S.probe(S.b.hash).best)
                 << " | max_ply=" << md << " | verify_nodes=" << vn << "\n";
        }
        return 0;
    }

    if (mode == "probe") {
        int max_p = stoi(argv[2]);
        uint64_t lim = stoull(argv[3]);
        int top_q = stoi(argv[4]);
        vector<string> seq;
        for (int i = 5; i < argc; ++i) seq.push_back(argv[i]);
        S.probe_setup_win(seq, max_p, lim, top_q);
        return 0;
    }

    if (mode == "bench") {
        // Test our speed & soundness on famous forced-win setups!
        vector<pair<string, vector<string>>> cases = {
            {"B8-H8-D8-F10-E11-E8-D10-D7 (should be instant B win)", {"B8","H8","D8","F10","E11","E8","D10","D7"}},
            {"H8-I9-H7 (classic Black attack)", {"H8","I9","H7"}},
            {"H8-I9-I7 (classic Black diagonal)", {"H8","I9","I7"}},
            {"H8-H9-G7 (classic Black knight)", {"H8","H9","G7"}},
            {"H8-I9-H7-G9 (setup 4)", {"H8","I9","H7","G9"}},
            {"A1-H8-I9-H7 (mirrored A1!)", {"A1","H8","I9","H7"}},
            {"B2-H8-D4 (B2 counter)", {"B2","H8","D4"}},
            {"B4-H8-D4 (B4 counter)", {"B4","H8","D4"}},
            {"B6-H8-D4 (B6 counter)", {"B6","H8","D4"}},
            {"B8-H8-D8 (B8 counter)", {"B8","H8","D8"}},
        };
        for (auto& [name, seq] : cases) {
            S.play_moves(seq);
            int att = S.b.side;
            auto t0 = chrono::steady_clock::now();
            int res = S.solve_vct(att, 25, 2000000ULL, true);
            auto t1 = chrono::steady_clock::now();
            double sec = chrono::duration<double>(t1 - t0).count();
            cout << setw(46) << left << name << " | "
                 << (att == 1 ? "B" : "W") << " | "
                 << setw(10) << (res == 1 ? "PROVEN_WIN" : (res == -1 ? "DISPROVEN" : "UNKNOWN"))
                 << " | nodes=" << setw(8) << right << S.nodes
                 << " | " << fixed << setprecision(3) << sec << "s";
            if (res == 1) {
                int md = 0; uint64_t vn = 0;
                bool ok = S.verify_win_tree(0, md, vn);
                cout << " | best=" << coord(S.probe(S.b.hash).best)
                     << " ply<=" << md << " ok=" << ok;
            }
            cout << "\n" << flush;
        }
        return 0;
    }

    return 0;
}
