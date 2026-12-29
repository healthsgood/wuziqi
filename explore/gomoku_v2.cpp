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

// Freestyle Gomoku (15x15, 5+ in a row wins, no forbidden moves)
// v2: Sound VCF + Sound VCT (with exact Open-3 defense set + counter-four checks)
//     + Iterative-Deepening Alpha-Beta with VCT leaf checks

static constexpr int N = 15;
static constexpr int CELLS = N * N;
static constexpr int DX[4] = {1, 0, 1, 1};
static constexpr int DY[4] = {0, 1, 1, -1};
static constexpr int INF = 100000000;
static constexpr int WIN_SCORE = 10000000;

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

static inline int count_winning_empties(const int line[11]) {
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
    int win_cnt = count_winning_empties(line);
    if (win_cnt >= 2) return LC_OPEN_FOUR;
    if (win_cnt == 1) return LC_HALF_FOUR;

    bool can_open_four = false;
    bool can_half_four = false;
    for (int i = 1; i <= 9; ++i) {
        if (line[i] == 0 && abs(i - 5) <= 4) {
            line[i] = 1;
            int wc = count_winning_empties(line);
            line[i] = 0;
            if (wc >= 2) { can_open_four = true; break; }
            else if (wc == 1) can_half_four = true;
        }
    }
    if (can_open_four) return LC_OPEN_THREE;
    if (can_half_four) return LC_HALF_THREE;

    int best_stones = 0, open_windows = 0;
    for (int start = 1; start <= 5; ++start) {
        bool blocked = false;
        int stones = 0;
        for (int k = 0; k < 5; ++k) {
            int v = line[start + k];
            if (v == 2) { blocked = true; break; }
            if (v == 1) ++stones;
        }
        if (!blocked) {
            ++open_windows;
            if (stones > best_stones) best_stones = stones;
        }
    }
    if (best_stones >= 2 && open_windows >= 2) return LC_OPEN_TWO;
    if (best_stones >= 2) return LC_TWO;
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

static uint64_t zobrist_piece[2][CELLS];
static uint64_t zobrist_side;

static void init_zobrist() {
    mt19937_64 rng(0x9E3779B97F4A7C15ULL);
    for (int p = 0; p < 2; ++p)
        for (int i = 0; i < CELLS; ++i)
            zobrist_piece[p][i] = rng();
    zobrist_side = rng();
}

static string coord(int idx) {
    return string(1, (char)('A' + (idx % N))) + to_string((idx / N) + 1);
}

static int parse_coord(const string& s) {
    int c = toupper(s[0]) - 'A';
    int r = stoi(s.substr(1)) - 1;
    return r * N + c;
}

// Fast VCT transposition table (stores WIN or FAIL up to given depth/budget)
struct VCTEntry {
    uint64_t key = 0;
    int8_t status = 0;   // 0=empty, 1=WIN, -1=FAIL(unknown at depth)
    uint8_t depth = 0;
    uint8_t best = 255;
    uint8_t max_t3 = 0;
};

static constexpr int VTT_SIZE = 1 << 22;
static constexpr int VTT_MASK = VTT_SIZE - 1;
static vector<VCTEntry> vtt(VTT_SIZE);

static void clear_vtt() {
    fill(vtt.begin(), vtt.end(), VCTEntry{});
}

struct MoveShape {
    uint8_t fives = 0;
    uint8_t open4 = 0;
    uint8_t half4 = 0;
    uint8_t open3 = 0;
    uint8_t half3 = 0;
    uint8_t open2 = 0;
    uint8_t two = 0;
    int score() const {
        if (fives) return 10000000;
        if (open4 || half4 >= 2) return 500000;
        if (half4 && open3) return 200000;
        if (open3 >= 2) return 80000;
        return half4 * 1800 + open3 * 2200 + half3 * 260 + open2 * 140 + two * 25;
    }
};

struct Board {
    uint8_t cells[CELLS] = {};
    uint8_t near_cnt[CELLS] = {}; // Chebyshev dist <= 2
    int stones = 0;
    int side = 1; // 1=B, 2=W
    uint64_t hash = 0;
    int last_winner = 0;

    // Track per-cell shapes for both players? Line LUT is already super fast (~40ns).
    // Incremental 5-cell window counts
    struct Window { uint8_t pos[5]; };
    vector<Window> windows;
    vector<vector<int>> cell_windows;
    vector<uint8_t> win_b, win_w;

    void init() {
        fill(begin(cells), end(cells), 0);
        fill(begin(near_cnt), end(near_cnt), 0);
        stones = 0; side = 1; hash = 0; last_winner = 0;
        if (windows.empty()) {
            cell_windows.assign(CELLS, {});
            for (int r = 0; r < N; ++r) {
                for (int c = 0; c < N; ++c) {
                    for (int d = 0; d < 4; ++d) {
                        int er = r + 4 * DY[d], ec = c + 4 * DX[d];
                        if (er >= 0 && er < N && ec >= 0 && ec < N) {
                            Window w;
                            int wid = (int)windows.size();
                            for (int k = 0; k < 5; ++k) {
                                int idx = (r + k * DY[d]) * N + (c + k * DX[d]);
                                w.pos[k] = (uint8_t)idx;
                                cell_windows[idx].push_back(wid);
                            }
                            windows.push_back(w);
                        }
                    }
                }
            }
        }
        win_b.assign(windows.size(), 0);
        win_w.assign(windows.size(), 0);
    }

    inline void place(int idx) {
        int p = side;
        cells[idx] = (uint8_t)p;
        ++stones;
        hash ^= zobrist_piece[p - 1][idx] ^ zobrist_side;
        int r = idx / N, c = idx % N;
        for (int dr = -2; dr <= 2; ++dr) {
            int nr = r + dr; if (nr < 0 || nr >= N) continue;
            for (int dc = -2; dc <= 2; ++dc) {
                int nc = c + dc; if (nc < 0 || nc >= N) continue;
                near_cnt[nr * N + nc]++;
            }
        }
        auto& wc = (p == 1) ? win_b : win_w;
        for (int wid : cell_windows[idx]) {
            if (++wc[wid] == 5) last_winner = p;
        }
        side = 3 - side;
    }

    inline void undo(int idx) {
        side = 3 - side;
        int p = side;
        cells[idx] = 0;
        --stones;
        hash ^= zobrist_piece[p - 1][idx] ^ zobrist_side;
        int r = idx / N, c = idx % N;
        for (int dr = -2; dr <= 2; ++dr) {
            int nr = r + dr; if (nr < 0 || nr >= N) continue;
            for (int dc = -2; dc <= 2; ++dc) {
                int nc = c + dc; if (nc < 0 || nc >= N) continue;
                near_cnt[nr * N + nc]--;
            }
        }
        auto& wc = (p == 1) ? win_b : win_w;
        for (int wid : cell_windows[idx]) {
            --wc[wid];
        }
        last_winner = 0;
    }

    inline uint8_t dir_class(int idx, int d, int p) const {
        int r = idx / N, c = idx % N;
        int code = 0, ti = 0;
        for (int k = -5; k <= 5; ++k) {
            if (k == 0) continue;
            int nr = r + k * DY[d], nc = c + k * DX[d];
            int v;
            if (nr < 0 || nr >= N || nc < 0 || nc >= N) v = 2;
            else {
                int x = cells[nr * N + nc];
                v = (x == 0) ? 0 : (x == p ? 1 : 2);
            }
            code += v * pow3[ti++];
        }
        return line_lut[code];
    }

    inline MoveShape analyze_cell(int idx, int p) const {
        MoveShape ms;
        for (int d = 0; d < 4; ++d) {
            switch (dir_class(idx, d, p)) {
                case LC_FIVE: ms.fives++; break;
                case LC_OPEN_FOUR: ms.open4++; break;
                case LC_HALF_FOUR: ms.half4++; break;
                case LC_OPEN_THREE: ms.open3++; break;
                case LC_HALF_THREE: ms.half3++; break;
                case LC_OPEN_TWO: ms.open2++; break;
                case LC_TWO: ms.two++; break;
                default: break;
            }
        }
        return ms;
    }

    // Extract exact defense cells against an OPEN_THREE created by 'p' playing at 'm' in dir 'd'.
    // Note: called AFTER placing 'p' at 'm'.
    // A defense cell 'def' is any empty cell on that line within distance 5 of 'm'
    // such that if 'opp' plays 'def', 'p' no longer has an empty cell on that line
    // within distance 4 of 'm' that creates LC_OPEN_FOUR (or LC_FIVE).
    void collect_open3_defenses(int m, int d, int p, uint8_t is_def[CELLS]) const {
        int r = m / N, c = m % N;
        int opp = 3 - p;
        // Gather empty cells on line within [-5, +5]
        int line_pos[11];
        int orig_state[11];
        for (int k = -5; k <= 5; ++k) {
            int nr = r + k * DY[d], nc = c + k * DX[d];
            if (nr < 0 || nr >= N || nc < 0 || nc >= N) {
                line_pos[k + 5] = -1;
                orig_state[k + 5] = 2;
            } else {
                int idx = nr * N + nc;
                line_pos[k + 5] = idx;
                orig_state[k + 5] = (cells[idx] == 0) ? 0 : (cells[idx] == p ? 1 : 2);
            }
        }
        // Check which empty cells 'f' on the line would give p an OPEN_FOUR or FIVE
        auto has_open4_move = [&](const int st[11]) -> bool {
            int tmp[11];
            for (int i = 0; i < 11; ++i) tmp[i] = st[i];
            for (int i = 0; i < 11; ++i) {
                if (tmp[i] == 0 && abs(i - 5) <= 4) {
                    tmp[i] = 1;
                    bool win_now = has_five_at(tmp, i);
                    int wc = win_now ? 2 : count_winning_empties(tmp);
                    tmp[i] = 0;
                    if (wc >= 2) return true;
                }
            }
            return false;
        };
        if (!has_open4_move(orig_state)) return; // safety check
        for (int i = 0; i < 11; ++i) {
            if (orig_state[i] == 0 && line_pos[i] >= 0) {
                orig_state[i] = 2; // pretend opp blocks at i
                if (!has_open4_move(orig_state)) {
                    is_def[line_pos[i]] = 1;
                }
                orig_state[i] = 0;
            }
        }
        (void)opp;
    }

    // Sound VCF: Victory by Continuous Fours for attacker = side.
    // Returns winning move or -1.
    int vcf(int depth, uint64_t& nodes, uint64_t limit) {
        if (nodes >= limit || depth <= 0) return -1;
        ++nodes;
        int my = side, opp = 3 - my;
        vector<int> f4;
        for (int i = 0; i < CELLS; ++i) {
            if (cells[i] != 0 || near_cnt[i] == 0) continue;
            MoveShape ms = analyze_cell(i, my);
            if (ms.fives) return i;
            if (analyze_cell(i, opp).fives) return -1; // opp threatens five
            if (ms.open4 || ms.half4 >= 2) f4.insert(f4.begin(), i);
            else if (ms.half4) f4.push_back(i);
        }
        if (depth == 1) {
            for (int m : f4) {
                auto ms = analyze_cell(m, my);
                if (ms.open4 || ms.half4 >= 2) return m;
            }
            return -1;
        }
        for (int m : f4) {
            auto ms0 = analyze_cell(m, my);
            if (ms0.open4 || ms0.half4 >= 2) return m;
            place(m);
            // Find my winning squares (opp must block) and opp fives
            int blocks[4], bc = 0;
            bool opp_five = false;
            for (int i = 0; i < CELLS; ++i) {
                if (cells[i] != 0 || near_cnt[i] == 0) continue;
                if (analyze_cell(i, opp).fives) { opp_five = true; break; }
                if (analyze_cell(i, my).fives) {
                    if (bc < 4) blocks[bc++] = i;
                }
            }
            if (!opp_five) {
                if (bc >= 2) { undo(m); return m; }
                if (bc == 1) {
                    int b = blocks[0];
                    place(b);
                    int sub = vcf(depth - 1, nodes, limit);
                    undo(b);
                    if (sub != -1) { undo(m); return m; }
                }
            }
            undo(m);
        }
        return -1;
    }

    // Sound VCT: Victory by Continuous Threats (fours + open-threes) for attacker = side.
    // Returns winning move idx or -1. Guaranteed sound when returning >= 0!
    // max_t3: max number of open-three steps allowed along any line (keeps branching tractable).
    int vct(int depth, int max_t3, uint64_t& nodes, uint64_t limit, bool use_tt = true) {
        if (nodes >= limit || depth <= 0) return -1;
        ++nodes;

        if (use_tt) {
            VCTEntry& te = vtt[hash & VTT_MASK];
            if (te.key == hash && te.status != 0) {
                if (te.status == 1 && te.depth <= depth && te.max_t3 <= max_t3) return te.best;
                if (te.status == -1 && te.depth >= depth && te.max_t3 >= max_t3) return -1;
            }
        }

        int my = side, opp = 3 - my;

        // First scan immediate threats
        int opp_fives[4], ofc = 0;
        struct ThreatMove { int idx; int prio; uint8_t kind; };
        // kind: 0=open4/double4, 1=4-3, 2=half4, 3=double3, 4=open3
        vector<ThreatMove> tmoves;
        tmoves.reserve(24);

        for (int i = 0; i < CELLS; ++i) {
            if (cells[i] != 0 || near_cnt[i] == 0) continue;
            MoveShape ms = analyze_cell(i, my);
            if (ms.fives) {
                if (use_tt) vtt[hash & VTT_MASK] = {hash, 1, 1, (uint8_t)i, 0};
                return i;
            }
            MoveShape os = analyze_cell(i, opp);
            if (os.fives) {
                if (ofc < 4) opp_fives[ofc++] = i;
            }
            if (ms.open4 || ms.half4 >= 2) tmoves.push_back({i, 100000 + ms.open3 * 1000, 0});
            else if (ms.half4 && ms.open3) tmoves.push_back({i, 50000 + ms.half3 * 100, 1});
            else if (ms.half4) tmoves.push_back({i, 20000 + ms.half3 * 100 + ms.open2 * 20, 2});
            else if (ms.open3 >= 2 && max_t3 > 0) tmoves.push_back({i, 10000 + ms.half3 * 100, 3});
            else if (ms.open3 == 1 && max_t3 > 0) {
                int bonus = ms.half3 * 150 + ms.open2 * 40 + (int)(os.open3 * 200);
                tmoves.push_back({i, 1000 + bonus, 4});
            }
        }

        if (ofc > 0) {
            // Defender has a 5-threat; attacker must block (and we fail conservatively in VCT unless blocking gives a win).
            if (ofc >= 2) {
                if (use_tt) vtt[hash & VTT_MASK] = {hash, -1, (uint8_t)depth, 255, (uint8_t)max_t3};
                return -1;
            }
            // If the single forced block itself happens to make a threat and we still have depth, check it!
            int blk = opp_fives[0];
            MoveShape ms = analyze_cell(blk, my);
            if (ms.open4 || ms.half4 >= 2 || ms.half4 || (ms.open3 && max_t3 > 0)) {
                tmoves.clear();
                uint8_t k = (ms.open4 || ms.half4 >= 2) ? 0 : (ms.half4 ? (ms.open3 ? 1 : 2) : (ms.open3 >= 2 ? 3 : 4));
                tmoves.push_back({blk, 1, k});
            } else {
                if (use_tt) vtt[hash & VTT_MASK] = {hash, -1, (uint8_t)depth, 255, (uint8_t)max_t3};
                return -1;
            }
        } else {
            sort(tmoves.begin(), tmoves.end(), [](const ThreatMove& a, const ThreatMove& b) {
                return a.prio > b.prio;
            });
        }

        for (const auto& tm : tmoves) {
            if (nodes >= limit) return -1;
            int m = tm.idx;

            // Check fast win via open4/double4 (only safe when ofc==0 OR m==opp_fives[0])
            if (tm.kind == 0) {
                // Verify opp won't have a FIVE after we play m (always true since ofc==0 or m blocked the only five)
                if (use_tt) vtt[hash & VTT_MASK] = {hash, 1, 1, (uint8_t)m, 0};
                return m;
            }

            if (depth == 1) continue; // Need at least 2 attacker moves for non-immediate wins

            place(m);
            // After attacker plays m, inspect opp's exact tactical situation:
            // 1. Does opp have a FIVE right now? -> m fails (unless m blocked it, already checked).
            int my_fives[4], mfc = 0;
            bool opp_has_five = false;
            bool opp_has_open4 = false;
            vector<int> opp_counter4;

            for (int i = 0; i < CELLS; ++i) {
                if (cells[i] != 0 || near_cnt[i] == 0) continue;
                MoveShape os = analyze_cell(i, opp);
                if (os.fives) { opp_has_five = true; break; }
                if (os.open4 || os.half4 >= 2) opp_has_open4 = true;
                if (os.half4) opp_counter4.push_back(i);
                MoveShape ms = analyze_cell(i, my);
                if (ms.fives && mfc < 4) my_fives[mfc++] = i;
            }
            if (opp_has_five) { undo(m); continue; }
            if (mfc >= 2) {
                undo(m);
                if (use_tt) vtt[hash & VTT_MASK] = {hash, 1, 1, (uint8_t)m, 0};
                return m;
            }

            if (mfc == 1) {
                // Forced 1-move defense: opp MUST play my_fives[0]!
                int b = my_fives[0];
                place(b);
                int sub = vct(depth - 1, max_t3, nodes, limit, use_tt);
                undo(b);
                if (sub != -1) {
                    undo(m);
                    if (use_tt) vtt[hash & VTT_MASK] = {hash, 1, (uint8_t)depth, (uint8_t)m, (uint8_t)max_t3};
                    return m;
                }
            } else if (tm.kind == 3 || tm.kind == 4) {
                // Open-three or double-three!
                // If opp already has an open4 (and we didn't make a 4-threat), opp wins!
                if (opp_has_open4) { undo(m); continue; }

                // Collect EXACT defense set for every OPEN_THREE direction created by m!
                uint8_t is_def[CELLS] = {};
                // A defense cell must defeat ALL open-threes simultaneously (intersection across directions),
                // OR be a counter-four (which forces attacker to respond to the 4 first!).
                vector<uint8_t> dir_masks[4];
                int t3_dirs = 0;
                // Temporarily inspect the line class at m BEFORE placing m — simpler: check with m removed!
                undo(m);
                int o3_dir_list[4];
                for (int d = 0; d < 4; ++d) {
                    if (dir_class(m, d, my) == LC_OPEN_THREE) o3_dir_list[t3_dirs++] = d;
                }
                place(m);

                if (t3_dirs == 0) { undo(m); continue; } // sanity

                // Start with union? NO: to stop a SINGLE open-three, defender plays any cell in its def set.
                // To stop TWO open-threes simultaneously (with a non-counter-four move), defender must play
                // a cell in the INTERSECTION of both open-three def sets!
                for (int idx = 0; idx < t3_dirs; ++idx) {
                    uint8_t local_def[CELLS] = {};
                    collect_open3_defenses(m, o3_dir_list[idx], my, local_def);
                    if (idx == 0) {
                        for (int i = 0; i < CELLS; ++i) is_def[i] = local_def[i];
                    } else {
                        for (int i = 0; i < CELLS; ++i) is_def[i] &= local_def[i];
                    }
                }
                // Wait: what if one move blocks an OPEN_THREE by turning it from OPEN_THREE into HALF_THREE,
                // OR what if Defender has a counter-four (half4/open4/double4)?
                // ALWAYS include ALL counter-four squares of Defender!
                for (int cf : opp_counter4) is_def[cf] = 1;

                // Collect final defense list
                vector<int> defs;
                defs.reserve(16);
                for (int i = 0; i < CELLS; ++i) {
                    if (is_def[i]) defs.push_back(i);
                }

                // Wait: if defs is empty AND opp has no counter-four -> DOUBLE-THREE WIN!!
                if (defs.empty()) {
                    undo(m);
                    if (use_tt) vtt[hash & VTT_MASK] = {hash, 1, 1, (uint8_t)m, (uint8_t)max_t3};
                    return m;
                }

                // Verify ALL defenses lose to VCT!
                bool all_win = true;
                for (int d_move : defs) {
                    place(d_move);
                    int sub = vct(depth - 1, max_t3 - 1, nodes, limit, use_tt);
                    undo(d_move);
                    if (sub == -1) { all_win = false; break; }
                    if (nodes >= limit) { all_win = false; break; }
                }
                if (all_win) {
                    undo(m);
                    if (use_tt) vtt[hash & VTT_MASK] = {hash, 1, (uint8_t)depth, (uint8_t)m, (uint8_t)max_t3};
                    return m;
                }
            }
            undo(m);
        }

        if (use_tt && nodes < limit) {
            vtt[hash & VTT_MASK] = {hash, -1, (uint8_t)depth, 255, (uint8_t)max_t3};
        }
        return -1;
    }

    // Iterative-deepening VCT helper
    int find_vct(int max_d, int max_t3, uint64_t limit, int& out_d, uint64_t& out_nodes) {
        clear_vtt();
        out_nodes = 0;
        for (int d = 1; d <= max_d; ++d) {
            int t3 = min(max_t3, max(0, (d + 1) / 2));
            uint64_t step_nodes = 0;
            int m = vct(d, t3, step_nodes, limit - out_nodes, true);
            out_nodes += step_nodes;
            if (m != -1) { out_d = d; return m; }
            if (out_nodes >= limit) break;
        }
        out_d = -1;
        return -1;
    }

    // Double-check a claimed VCT winning move is 100% sound by reconstructing a quick verification depth-limited check?
    // (Our vct() is already sound; this prints the forcing sequence.)
    void print_vct_line(int max_d, int max_t3) {
        int d = 0; uint64_t n = 0;
        int m = find_vct(max_d, max_t3, 30000000ULL, d, n);
        if (m == -1) {
            cout << "  No VCT found up to d=" << max_d << " (max_t3=" << max_t3 << ", nodes=" << n << ")\n";
        } else {
            cout << "  *** SOUND VCT WIN FOUND! *** move=" << coord(m) << " attacker_depth<=" << d
                 << " (<= " << (2 * d + 1) << " plies) nodes=" << n << "\n";
        }
    }

    // Static eval for alpha-beta (balanced)
    int eval() const {
        static constexpr int W[5] = {0, 10, 110, 1000, 16000};
        int my = side, opp = 3 - my;
        int s = 0;
        for (size_t i = 0; i < windows.size(); ++i) {
            int mc = (my == 1) ? win_b[i] : win_w[i];
            int oc = (my == 1) ? win_w[i] : win_b[i];
            if (mc > 0 && oc == 0) s += W[mc];
            else if (oc > 0 && mc == 0) s -= W[oc];
        }
        int my5 = 0, op5 = 0, my4o = 0, op4o = 0;
        int my3o = 0, op3o = 0, my4h = 0, op4h = 0;
        for (int i = 0; i < CELLS; ++i) {
            if (cells[i] != 0 || near_cnt[i] == 0) continue;
            auto ms = analyze_cell(i, my);
            if (ms.fives) ++my5;
            if (ms.open4 || ms.half4 >= 2) ++my4o;
            if (ms.half4) ++my4h;
            if (ms.open3) ++my3o;
            auto os = analyze_cell(i, opp);
            if (os.fives) ++op5;
            if (os.open4 || os.half4 >= 2) ++op4o;
            if (os.half4) ++op4h;
            if (os.open3) ++op3o;
        }
        if (my5) return WIN_SCORE - 1;
        if (op5 >= 2) return -(WIN_SCORE - 2);
        if (op5 == 0 && my4o) return WIN_SCORE - 3;
        if (op4o && my4h == 0) return -(WIN_SCORE - 4);
        s += (my3o - op3o) * 1200 + (my4h - op4h) * 900;
        return s;
    }
};

static int play_seq(Board& b, const vector<string>& moves) {
    b.init();
    for (const auto& s : moves) {
        int idx = parse_coord(s);
        b.place(idx);
    }
    return b.stones;
}

// Evaluate a position after White plays 'wmove', assuming Black plays best counter from top candidates,
// testing whether White has a SOUND VCT win against EVERY single Black defense!
static void test_white_vct_against_all_black_replies(const string& b_open, const string& w_reply, int max_d, int max_t3, uint64_t limit_per) {
    Board b;
    play_seq(b, {b_open, w_reply});
    cout << "\n=== Testing: 1.B " << b_open << "  2.W " << w_reply << " ===\n";
    // Check White's immediate VCT? Wait, it's Black's turn (move 3).
    // List all unique plausible Black replies (center + near stones)
    vector<pair<int,int>> cands;
    for (int i = 0; i < CELLS; ++i) {
        if (b.cells[i] != 0 || b.near_cnt[i] == 0) continue;
        int r = i / N, c = i % N;
        int dist = max(abs(r - 7), abs(c - 7));
        int prio = -dist * 10;
        // Bonus if near Black's stone too
        int br = parse_coord(b_open) / N, bc = parse_coord(b_open) % N;
        int bdist = max(abs(r - br), abs(c - bc));
        if (bdist <= 2) prio += 30;
        cands.push_back({prio, i});
    }
    sort(cands.begin(), cands.end(), [](auto& a, auto& c){ return a.first > c.first; });
    int survived = 0, killed = 0;
    vector<string> survivors;
    for (auto& [_, m3] : cands) {
        b.place(m3);
        int d = 0; uint64_t n = 0;
        int wm = b.find_vct(max_d, max_t3, limit_per, d, n);
        b.undo(m3);
        if (wm != -1) {
            ++killed;
        } else {
            ++survived;
            survivors.push_back(coord(m3));
        }
    }
    cout << "  Black replies tested: " << cands.size()
         << " | VCT-KILLED by White: " << killed
         << " | SURVIVED (<= d=" << max_d << "): " << survived << "\n";
    if (!survivors.empty()) {
        cout << "  Survivors: ";
        for (size_t i = 0; i < min(survivors.size(), (size_t)25); ++i) cout << survivors[i] << " ";
        if (survivors.size() > 25) cout << "...";
        cout << "\n";
    }
}

// Check a position with a real alpha-beta + VCT search
struct ABEntry {
    uint64_t key = 0;
    int32_t score = 0;
    int16_t depth = -1;
    uint8_t flag = 0;
    uint8_t best = 255;
};

static constexpr int ATT_SIZE = 1 << 22;
static constexpr int ATT_MASK = ATT_SIZE - 1;
static vector<ABEntry> att(ATT_SIZE);

static void clear_att() { fill(att.begin(), att.end(), ABEntry{}); }

struct ABSearcher {
    Board b;
    uint64_t nodes = 0;
    uint64_t limit = 10000000ULL;
    bool aborted = false;
    int width = 12;
    int vct_d = 6;
    int vct_t3 = 3;
    uint64_t vct_limit = 4000;

    int negamax(int depth, int alpha, int beta, int ply) {
        if (++nodes >= limit) { aborted = true; return 0; }
        if (b.last_winner != 0) return -(WIN_SCORE - ply);
        if (b.stones == CELLS) return 0;

        int orig_alpha = alpha;
        ABEntry& te = att[b.hash & ATT_MASK];
        int tt_move = -1;
        if (te.key == b.hash && te.flag != 0) {
            tt_move = (te.best == 255) ? -1 : te.best;
            if (te.depth >= depth) {
                int s = te.score;
                if (s > WIN_SCORE - 1000) s -= ply;
                else if (s < -(WIN_SCORE - 1000)) s += ply;
                if (te.flag == 1) return s;
                if (te.flag == 2 && s >= beta) return s;
                if (te.flag == 3 && s <= alpha) return s;
            }
        }

        // Check immediate five or forced blocks first
        int my = b.side, opp = 3 - my;
        int my_win = -1;
        int opp_wins[4], owc = 0;
        struct C { int idx; int prio; };
        vector<C> cands;
        cands.reserve(48);
        for (int i = 0; i < CELLS; ++i) {
            if (b.cells[i] != 0 || b.near_cnt[i] == 0) continue;
            MoveShape ms = b.analyze_cell(i, my);
            if (ms.fives) { my_win = i; break; }
            MoveShape os = b.analyze_cell(i, opp);
            if (os.fives && owc < 4) opp_wins[owc++] = i;
            if (depth > 0) {
                int r = i / N, c = i % N;
                int cb = max(0, 8 - max(abs(r - 7), abs(c - 7))) * 4;
                int p = ms.score() + (int)(os.score() * 0.92) + cb;
                cands.push_back({i, p});
            }
        }
        if (my_win != -1) {
            te = {b.hash, WIN_SCORE - ply - 1 + ply, (int16_t)max(depth, 1), 1, (uint8_t)my_win};
            return WIN_SCORE - ply - 1;
        }
        if (owc >= 2) return -(WIN_SCORE - ply - 2);

        // If no opponent immediate five, check sound VCT!
        if (owc == 0 && b.stones >= 5 && vct_d > 0) {
            uint64_t vn = 0;
            int vd = (depth >= 2) ? vct_d : max(4, vct_d - 2);
            int vt = (depth >= 2) ? vct_t3 : max(2, vct_t3 - 1);
            int vm = b.vct(vd, vt, vn, vct_limit, false);
            if (vm != -1) {
                int ws = WIN_SCORE - ply - 20;
                te = {b.hash, ws + ply, (int16_t)max(depth, 1), 1, (uint8_t)vm};
                return ws;
            }
        }

        if (depth <= 0) return b.eval();

        if (owc == 1) {
            cands.clear();
            cands.push_back({opp_wins[0], WIN_SCORE - 1});
        } else {
            sort(cands.begin(), cands.end(), [](const C& a, const C& b){ return a.prio > b.prio; });
            if (!cands.empty() && cands[0].prio >= 500000) {
                cands.resize(1);
            } else {
                int w = (depth >= 5) ? width : max(8, width - 3);
                if ((int)cands.size() > w) cands.resize(w);
            }
        }
        if (cands.empty()) return 0;

        if (tt_move != -1) {
            for (size_t i = 0; i < cands.size(); ++i) {
                if (cands[i].idx == tt_move) { swap(cands[0], cands[i]); break; }
            }
        }

        int best_s = -INF, best_m = cands[0].idx;
        int ext = (owc == 1) ? 1 : 0;
        for (size_t i = 0; i < cands.size(); ++i) {
            int m = cands[i].idx;
            b.place(m);
            int sc;
            if (i == 0) sc = -negamax(depth - 1 + ext, -beta, -alpha, ply + 1);
            else {
                sc = -negamax(depth - 1 + ext, -alpha - 1, -alpha, ply + 1);
                if (!aborted && sc > alpha && sc < beta)
                    sc = -negamax(depth - 1 + ext, -beta, -alpha, ply + 1);
            }
            b.undo(m);
            if (aborted) return 0;
            if (sc > best_s) { best_s = sc; best_m = m; }
            if (sc > alpha) alpha = sc;
            if (alpha >= beta) break;
        }
        int ss = best_s;
        if (ss > WIN_SCORE - 1000) ss += ply;
        else if (ss < -(WIN_SCORE - 1000)) ss -= ply;
        te.key = b.hash; te.score = ss; te.depth = (int16_t)depth; te.best = (uint8_t)best_m;
        te.flag = (best_s <= orig_alpha) ? 3 : (best_s >= beta ? 2 : 1);
        return best_s;
    }

    void probe_seq(const vector<string>& moves, int max_d, uint64_t node_lim, int w, int vd, int vt, uint64_t vlim) {
        clear_att();
        play_seq(b, moves);
        nodes = 0; limit = node_lim; aborted = false; width = w; vct_d = vd; vct_t3 = vt; vct_limit = vlim;
        int root_side = b.side; // 1=B, 2=W
        cout << "=== AB+VCT Probe:";
        for (auto& s : moves) cout << " " << s;
        cout << " (next=" << (root_side == 1 ? "B" : "W") << ", w=" << w << ", vct=" << vd << "/" << vt << ") ===\n";
        for (int d = 1; d <= max_d; ++d) {
            auto t0 = chrono::steady_clock::now();
            int s = negamax(d, -INF, INF, 0);
            auto t1 = chrono::steady_clock::now();
            double sec = chrono::duration<double>(t1 - t0).count();
            if (aborted) { cout << "  d=" << d << " ABORTED (" << nodes << " nodes)\n"; break; }
            int bscore = (root_side == 1) ? s : -s;
            string tag = to_string(bscore);
            if (bscore > WIN_SCORE - 1000) tag = "BLACK_WIN!";
            else if (bscore < -(WIN_SCORE - 1000)) tag = "WHITE_WIN!";
            ABEntry& te = att[b.hash & ATT_MASK];
            string bm = (te.key == b.hash && te.best != 255) ? coord(te.best) : "?";
            // PV
            vector<string> pv;
            Board copy = b;
            for (int k = 0; k < 14; ++k) {
                ABEntry& e = att[copy.hash & ATT_MASK];
                if (e.key != copy.hash || e.best == 255 || copy.cells[e.best] != 0) break;
                pv.push_back(coord(e.best));
                copy.place(e.best);
                if (copy.last_winner != 0) break;
            }
            cout << "  d=" << setw(2) << d << "  Black=" << setw(11) << tag
                 << "  best=" << setw(3) << bm << "  nodes=" << setw(8) << nodes
                 << "  " << fixed << setprecision(2) << sec << "s  PV:";
            for (auto& p : pv) cout << " " << p;
            cout << "\n" << flush;
            if (abs(bscore) > WIN_SCORE - 1000) break;
        }
    }
};

int main(int argc, char** argv) {
    init_tables();
    init_zobrist();

    string mode = (argc > 1) ? argv[1] : "verify";

    if (mode == "ab") {
        // ab max_d limit width vct_d vct_t3 vlim move1 move2 ...
        int max_d = stoi(argv[2]);
        uint64_t lim = stoull(argv[3]);
        int w = stoi(argv[4]);
        int vd = stoi(argv[5]);
        int vt = stoi(argv[6]);
        uint64_t vlim = stoull(argv[7]);
        vector<string> moves;
        for (int i = 8; i < argc; ++i) moves.push_back(argv[i]);
        ABSearcher S;
        S.probe_seq(moves, max_d, lim, w, vd, vt, vlim);
        return 0;
    }

    if (mode == "verify") {
        // Test our sound VCT on classic H8 + common replies!
        cout << "=== Sanity Check: Sound VCT on H8 + White replies ===\n";
        Board b;
        for (string w : {"H9", "I9", "I8", "G7", "F6", "A1", "J10", "H10", "I10"}) {
            play_seq(b, {"H8", w});
            cout << "1.B H8  2.W " << w << ":\n";
            b.print_vct_line(8, 5);
        }
        return 0;
    }

    if (mode == "seq") {
        // Test a specific move sequence: argv[2..k]
        vector<string> moves;
        for (int i = 2; i < argc; ++i) moves.push_back(argv[i]);
        Board b;
        play_seq(b, moves);
        cout << "Sequence:";
        for (auto& m : moves) cout << " " << m;
        cout << " (next=" << (b.side == 1 ? "B" : "W") << ")\n";
        b.print_vct_line(10, 6);
        return 0;
    }

    if (mode == "test_white") {
        int max_d = (argc > 2) ? stoi(argv[2]) : 7;
        int max_t3 = (argc > 3) ? stoi(argv[3]) : 4;
        uint64_t limit = (argc > 4) ? stoull(argv[4]) : 800000ULL;
        for (string p0 : {"A1", "B3", "B5", "B7", "B2", "B4", "B6", "B8", "C3"}) {
            test_white_vct_against_all_black_replies(p0, "H8", max_d, max_t3, limit);
        }
        return 0;
    }

    if (mode == "test_d4") {
        // Test 1.B p0 -> 2.W H8 -> 3.B D4 (or D8) specifically at deep VCT!
        int max_d = (argc > 2) ? stoi(argv[2]) : 10;
        int max_t3 = (argc > 3) ? stoi(argv[3]) : 6;
        uint64_t limit = (argc > 4) ? stoull(argv[4]) : 20000000ULL;
        Board b;
        vector<pair<string, string>> tests = {
            {"A1", "I9"}, {"A1", "H9"}, {"A1", "C3"},
            {"B2", "D4"}, {"B2", "I9"}, {"B2", "H9"},
            {"B4", "D4"}, {"B6", "D4"}, {"B8", "D8"},
            {"B3", "I9"}, {"B5", "I9"}, {"B7", "I9"},
            {"C3", "D4"}
        };
        cout << "=== Deep VCT Test: 1.B p0  2.W H8  3.B r3 (max_d=" << max_d << ", max_t3=" << max_t3 << ") ===\n";
        for (auto& [p0, r3] : tests) {
            play_seq(b, {p0, "H8", r3});
            cout << "1.B " << setw(3) << p0 << "  2.W H8  3.B " << setw(3) << r3 << ":\n";
            int d = 0; uint64_t n = 0;
            auto t0 = chrono::steady_clock::now();
            int m = b.find_vct(max_d, max_t3, limit, d, n);
            auto t1 = chrono::steady_clock::now();
            double s = chrono::duration<double>(t1 - t0).count();
            if (m != -1) {
                cout << "  -> WHITE VCT WIN! move=" << coord(m) << " d=" << d << " (<=" << (2 * d + 1)
                     << " plies) nodes=" << n << " (" << fixed << setprecision(2) << s << "s)\n" << flush;
            } else {
                cout << "  -> No White VCT found (nodes=" << n << ", " << fixed << setprecision(2) << s << "s)\n" << flush;
            }
        }
        return 0;
    }

    return 0;
}
