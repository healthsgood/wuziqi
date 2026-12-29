#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;

// Freestyle Gomoku (5 or more in a row wins, no forbidden moves)
// Parametric board size N x N (supports up to N=15)

static constexpr int MAX_N = 15;
static constexpr int MAX_CELLS = MAX_N * MAX_N;
static constexpr int INF = 100000000;
static constexpr int WIN_SCORE = 10000000;

static constexpr int DX[4] = {1, 0, 1, 1};
static constexpr int DY[4] = {0, 1, 1, -1};

// Line pattern scores for a single empty cell when placing player p there.
// Index 5 in arr[11] is the empty cell itself; value: 0=empty, 1=mine, 2=opp/wall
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

// Precomputed table for 10 neighbors (5 left, 5 right) encoded in base-3 (3^10 = 59049)
static uint8_t line_lut[59049];
static int pow3[10];

// Count if placing mine at pos in line[0..10] creates a 5-in-a-row
static inline bool has_five_at(const int line[11], int pos) {
    int cnt = 1;
    for (int i = pos - 1; i >= 0 && line[i] == 1; --i) ++cnt;
    for (int i = pos + 1; i < 11 && line[i] == 1; ++i) ++cnt;
    return cnt >= 5;
}

// Check if line[0..10] (with line[5]=1 already placed) has >= k distinct winning empties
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

// Exact tactical classification of placing 'mine' at index 5 in line[0..10]
static uint8_t classify_line_exact(const int orig[11]) {
    int line[11];
    for (int i = 0; i < 11; ++i) line[i] = orig[i];
    line[5] = 1;

    if (has_five_at(line, 5)) return LC_FIVE;

    int win_cnt = count_winning_empties(line);
    if (win_cnt >= 2) return LC_OPEN_FOUR;
    if (win_cnt == 1) return LC_HALF_FOUR;

    // Check if there exists an empty cell in [1..9] that creates an OPEN_FOUR
    bool can_open_four = false;
    bool can_half_four = false;
    for (int i = 1; i <= 9; ++i) {
        if (line[i] == 0) {
            // Only consider empties that share a 5-window with index 5
            if (abs(i - 5) <= 4) {
                line[i] = 1;
                int wc = count_winning_empties(line);
                line[i] = 0;
                if (wc >= 2) {
                    can_open_four = true;
                    break;
                } else if (wc == 1) {
                    can_half_four = true;
                }
            }
        }
    }
    if (can_open_four) return LC_OPEN_THREE;
    if (can_half_four) return LC_HALF_THREE;

    // Check open two (two empty cells in range forming open three? Fast check via window count)
    int best_stones = 0;
    int open_windows = 0;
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

static uint64_t zobrist_piece[2][MAX_CELLS];
static uint64_t zobrist_side;

static void init_zobrist() {
    mt19937_64 rng(0xC0FFEE123456789ULL);
    for (int p = 0; p < 2; ++p)
        for (int i = 0; i < MAX_CELLS; ++i)
            zobrist_piece[p][i] = rng();
    zobrist_side = rng();
}

struct TTEntry {
    uint64_t key = 0;
    int32_t score = 0;
    int16_t depth = -1;
    uint8_t flag = 0; // 0=empty, 1=exact, 2=lower, 3=upper
    uint8_t best = 255;
};

static constexpr int TT_SIZE = 1 << 22; // 4M entries (~64MB)
static constexpr int TT_MASK = TT_SIZE - 1;
static vector<TTEntry> tt(TT_SIZE);

static void clear_tt() {
    fill(tt.begin(), tt.end(), TTEntry{});
}

struct Board {
    int N = 15;
    int cells[MAX_CELLS] = {}; // 0=empty, 1=black, 2=white
    int near_cnt[MAX_CELLS] = {}; // count of stones within Chebyshev distance 2
    int stones = 0;
    int side = 1; // 1=black, 2=white
    uint64_t hash = 0;
    int last_winner = 0; // 0=none, 1=black, 2=white

    // Incremental 5-cell window counts
    struct Window {
        uint8_t pos[5];
    };
    vector<Window> windows;
    vector<vector<int>> cell_windows;
    vector<int> win_b, win_w;

    // Shape counts for quick eval: indexed by player (0=B,1=W), cell
    // We compute tactical class directly using line_lut (fast & exact!)

    void init(int n) {
        N = n;
        fill(begin(cells), end(cells), 0);
        fill(begin(near_cnt), end(near_cnt), 0);
        stones = 0;
        side = 1;
        hash = 0;
        last_winner = 0;
        windows.clear();
        cell_windows.assign(N * N, {});
        for (int r = 0; r < N; ++r) {
            for (int c = 0; c < N; ++c) {
                for (int d = 0; d < 4; ++d) {
                    int er = r + 4 * DY[d];
                    int ec = c + 4 * DX[d];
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
        win_b.assign(windows.size(), 0);
        win_w.assign(windows.size(), 0);
    }

    inline bool in_bounds(int r, int c) const {
        return r >= 0 && r < N && c >= 0 && c < N;
    }

    void place(int idx) {
        int p = side;
        cells[idx] = p;
        ++stones;
        hash ^= zobrist_piece[p - 1][idx] ^ zobrist_side;
        int r = idx / N, c = idx % N;
        for (int dr = -2; dr <= 2; ++dr) {
            int nr = r + dr;
            if (nr < 0 || nr >= N) continue;
            for (int dc = -2; dc <= 2; ++dc) {
                int nc = c + dc;
                if (nc < 0 || nc >= N) continue;
                near_cnt[nr * N + nc]++;
            }
        }
        auto& wc = (p == 1) ? win_b : win_w;
        for (int wid : cell_windows[idx]) {
            if (++wc[wid] == 5) last_winner = p;
        }
        side = 3 - side;
    }

    void undo(int idx) {
        side = 3 - side;
        int p = side;
        cells[idx] = 0;
        --stones;
        hash ^= zobrist_piece[p - 1][idx] ^ zobrist_side;
        int r = idx / N, c = idx % N;
        for (int dr = -2; dr <= 2; ++dr) {
            int nr = r + dr;
            if (nr < 0 || nr >= N) continue;
            for (int dc = -2; dc <= 2; ++dc) {
                int nc = c + dc;
                if (nc < 0 || nc >= N) continue;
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
        int opp = 3 - p;
        int code = 0;
        int ti = 0;
        for (int k = -5; k <= 5; ++k) {
            if (k == 0) continue;
            int nr = r + k * DY[d];
            int nc = c + k * DX[d];
            int v;
            if (nr < 0 || nr >= N || nc < 0 || nc >= N) v = 2;
            else {
                int x = cells[nr * N + nc];
                v = (x == 0) ? 0 : (x == p ? 1 : 2);
            }
            code += v * pow3[ti++];
        }
        (void)opp;
        return line_lut[code];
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
            int s = 0;
            s += half4 * 1800;
            s += open3 * 2200;
            s += half3 * 240;
            s += open2 * 140;
            s += two * 25;
            return s;
        }
    };

    inline MoveShape analyze_cell(int idx, int p) const {
        MoveShape ms;
        for (int d = 0; d < 4; ++d) {
            uint8_t lc = dir_class(idx, d, p);
            switch (lc) {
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

    // Window-based static evaluation (from side-to-move perspective)
    int evaluate() const {
        static constexpr int W_SCORE[5] = {0, 12, 120, 1100, 16000};
        int my = side, opp = 3 - side;
        int score = 0;
        int numW = (int)windows.size();
        const auto& myW = (my == 1) ? win_b : win_w;
        const auto& opW = (my == 1) ? win_w : win_b;
        for (int i = 0; i < numW; ++i) {
            int mc = myW[i], oc = opW[i];
            if (mc > 0 && oc == 0) {
                score += W_SCORE[mc] + (mc == 3 ? 300 : 0);
            } else if (oc > 0 && mc == 0) {
                // Slightly penalize opponent threats more since we also check forcing moves
                score -= W_SCORE[oc];
            }
        }
        // Check immediate tactical shapes for both sides on active empty cells
        int my_open3 = 0, my_half4 = 0, my_open4 = 0, my_five = 0;
        int op_open3 = 0, op_half4 = 0, op_open4 = 0, op_five = 0;
        int sz = N * N;
        for (int i = 0; i < sz; ++i) {
            if (cells[i] != 0 || near_cnt[i] == 0) continue;
            MoveShape ms = analyze_cell(i, my);
            if (ms.fives) { ++my_five; }
            if (ms.open4 || ms.half4 >= 2) ++my_open4;
            if (ms.half4) ++my_half4;
            if (ms.open3) ++my_open3;
            MoveShape os = analyze_cell(i, opp);
            if (os.fives) { ++op_five; }
            if (os.open4 || os.half4 >= 2) ++op_open4;
            if (os.half4) ++op_half4;
            if (os.open3) ++op_open3;
        }
        if (my_five) return WIN_SCORE - 1;
        if (op_five >= 2) return -(WIN_SCORE - 2);
        if (op_five == 0) {
            if (my_open4) return WIN_SCORE - 3;
            if (my_half4 && my_open3) score += 20000;
        }
        if (op_open4 && my_half4 == 0) return -(WIN_SCORE - 4);
        score += (my_open3 - op_open3) * 1400;
        score += (my_half4 - op_half4) * 900;
        // Center tiebreak bonus
        int mid = N / 2;
        for (int i = 0; i < sz; ++i) {
            if (cells[i] == 0) continue;
            int r = i / N, c = i % N;
            int dist = max(abs(r - mid), abs(c - mid));
            int bonus = max(0, mid - dist) * 6;
            score += (cells[i] == my) ? bonus : -bonus;
        }
        return score;
    }

    // Generate candidate moves with exact tactical forcing rules
    struct Cand {
        int idx;
        int prio;
    };

    void gen_moves(vector<Cand>& out, int max_moves) const {
        out.clear();
        int my = side, opp = 3 - side;
        int sz = N * N;
        if (stones == 0) {
            out.push_back({(N / 2) * N + (N / 2), 1000});
            return;
        }

        int my_win = -1;
        vector<int> opp_wins;
        vector<Cand> cands;
        cands.reserve(64);
        int mid = N / 2;

        for (int i = 0; i < sz; ++i) {
            if (cells[i] != 0 || near_cnt[i] == 0) continue;
            MoveShape ms = analyze_cell(i, my);
            if (ms.fives) {
                my_win = i;
                break;
            }
            MoveShape os = analyze_cell(i, opp);
            if (os.fives) {
                opp_wins.push_back(i);
            }
            int r = i / N, c = i % N;
            int center_bonus = max(0, 8 - max(abs(r - mid), abs(c - mid))) * 4;
            int p = ms.score() + (int)(os.score() * 0.92) + center_bonus;
            // Ensure cells adjacent to center still get picked when board is sparse
            if (stones <= 4 && max(abs(r - mid), abs(c - mid)) <= 2) p += 30;
            cands.push_back({i, p});
        }

        if (my_win != -1) {
            out.push_back({my_win, WIN_SCORE});
            return;
        }
        if (!opp_wins.empty()) {
            // Forced block! If >=2 distinct winning squares, still emit them (search detects loss)
            for (int idx : opp_wins) {
                out.push_back({idx, WIN_SCORE - 1});
            }
            return;
        }

        // Also always include center if empty and very early
        int center = mid * N + mid;
        if (stones <= 2 && cells[center] == 0 && near_cnt[center] == 0) {
            cands.push_back({center, 500});
        }

        sort(cands.begin(), cands.end(), [](const Cand& a, const Cand& b) {
            return a.prio > b.prio;
        });

        // If we have an open4 / double4, return just the top move!
        if (!cands.empty() && cands[0].prio >= 500000) {
            out.push_back(cands[0]);
            return;
        }

        int lim = min((int)cands.size(), max_moves);
        for (int i = 0; i < lim; ++i) out.push_back(cands[i]);
    }

    // Check immediate forced wins by continuous fours (VCF) for attacker = side
    // Returns winning move idx or -1. Bounded by max_depth (attacker moves).
    int vcf_search(int depth, uint64_t& nodes, uint64_t node_limit, bool use_tt = false) {
        if (nodes >= node_limit || depth <= 0) return -1;
        ++nodes;
        int my = side, opp = 3 - side;
        int sz = N * N;

        // First: immediate five?
        int opp_five_cnt = 0;
        int opp_five_pos = -1;
        vector<int> forcing;
        forcing.reserve(16);

        for (int i = 0; i < sz; ++i) {
            if (cells[i] != 0 || near_cnt[i] == 0) continue;
            MoveShape ms = analyze_cell(i, my);
            if (ms.fives) return i;
            MoveShape os = analyze_cell(i, opp);
            if (os.fives) {
                ++opp_five_cnt;
                opp_five_pos = i;
            }
            if (ms.open4 || ms.half4 >= 2) {
                forcing.insert(forcing.begin(), i);
            } else if (ms.half4) {
                forcing.push_back(i);
            }
        }
        if (opp_five_cnt > 0) {
            // In VCF attacker shouldn't be under threat unless counter-4? Actually if opp has five we can't ignore it.
            return -1;
        }
        if (depth == 1) {
            // Can only win immediately via open4/double4 if not already five (which is 3 plies)
            for (int m : forcing) {
                MoveShape ms = analyze_cell(m, my);
                if (ms.open4 || ms.half4 >= 2) return m;
            }
            return -1;
        }

        // Try each forcing move
        (void)opp_five_pos;
        (void)use_tt;
        for (int m : forcing) {
            place(m);
            if (last_winner == my) { undo(m); return m; }
            // Find all opp winning squares (my threats) and opp counter-fives
            vector<int> blocks;
            bool opp_has_five = false;
            for (int i = 0; i < sz; ++i) {
                if (cells[i] != 0 || near_cnt[i] == 0) continue;
                if (analyze_cell(i, opp).fives) { opp_has_five = true; break; }
                if (analyze_cell(i, my).fives) blocks.push_back(i);
            }
            if (!opp_has_five) {
                if (blocks.size() >= 2) {
                    undo(m);
                    return m; // Open 4 or double 4 -> guaranteed win!
                }
                if (blocks.size() == 1) {
                    int b = blocks[0];
                    place(b);
                    int sub = vcf_search(depth - 1, nodes, node_limit);
                    undo(b);
                    if (sub != -1) {
                        undo(m);
                        return m;
                    }
                }
            }
            undo(m);
        }
        return -1;
    }
};

struct Searcher {
    Board b;
    uint64_t nodes = 0;
    uint64_t node_limit = 500000;
    bool aborted = false;
    int max_width = 16;

    int negamax(int depth, int alpha, int beta, int ply) {
        if (++nodes >= node_limit) { aborted = true; return 0; }
        if (b.last_winner != 0) {
            return -(WIN_SCORE - ply);
        }
        if (b.stones == b.N * b.N) return 0; // Draw

        int orig_alpha = alpha;
        TTEntry& te = tt[b.hash & TT_MASK];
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

        if (depth <= 0) {
            // Check fast VCF at leaves for sharp tactics
            uint64_t vn = 0;
            if (b.vcf_search(5, vn, 300) != -1) return WIN_SCORE - ply - 10;
            return b.evaluate();
        }

        // Fast VCF check on internal nodes
        if (depth >= 2 && depth <= 8) {
            uint64_t vn = 0;
            int vm = b.vcf_search(6, vn, 500);
            if (vm != -1) return WIN_SCORE - ply - 10;
        }

        vector<Board::Cand> moves;
        int w = (depth >= 6) ? max_width : (depth >= 4 ? max(10, max_width - 2) : max(8, max_width - 4));
        b.gen_moves(moves, w);
        if (moves.empty()) return 0;

        // If forced multiple opponent fives -> immediate loss
        if (moves.size() >= 2 && moves[0].prio == WIN_SCORE - 1 && moves[1].prio == WIN_SCORE - 1) {
            return -(WIN_SCORE - ply - 1);
        }

        // Bring TT move to front if present
        if (tt_move != -1) {
            for (size_t i = 0; i < moves.size(); ++i) {
                if (moves[i].idx == tt_move) {
                    swap(moves[0], moves[i]);
                    break;
                }
            }
        }

        int best_score = -INF;
        int best_move = moves[0].idx;
        int ext = (moves.size() == 1 && moves[0].prio == WIN_SCORE - 1) ? 1 : 0; // Extend forced blocks

        for (size_t i = 0; i < moves.size(); ++i) {
            int m = moves[i].idx;
            b.place(m);
            int score;
            if (i == 0) {
                score = -negamax(depth - 1 + ext, -beta, -alpha, ply + 1);
            } else {
                score = -negamax(depth - 1 + ext, -alpha - 1, -alpha, ply + 1);
                if (!aborted && score > alpha && score < beta) {
                    score = -negamax(depth - 1 + ext, -beta, -alpha, ply + 1);
                }
            }
            b.undo(m);
            if (aborted) return 0;
            if (score > best_score) {
                best_score = score;
                best_move = m;
            }
            if (score > alpha) alpha = score;
            if (alpha >= beta) break;
        }

        int store_score = best_score;
        if (store_score > WIN_SCORE - 1000) store_score += ply;
        else if (store_score < -(WIN_SCORE - 1000)) store_score -= ply;
        te.key = b.hash;
        te.score = store_score;
        te.depth = (int16_t)depth;
        te.best = (uint8_t)best_move;
        if (best_score <= orig_alpha) te.flag = 3;
        else if (best_score >= beta) te.flag = 2;
        else te.flag = 1;
        return best_score;
    }

    struct Result {
        int score = 0;
        int best_move = -1;
        int depth_reached = 0;
        uint64_t total_nodes = 0;
        bool solved_win = false;
        bool solved_loss = false;
    };

    Result search_position(int max_depth, uint64_t total_limit, int width = 16) {
        max_width = width;
        nodes = 0;
        node_limit = total_limit;
        aborted = false;
        Result res;
        for (int d = 1; d <= max_depth; ++d) {
            int s = negamax(d, -INF, INF, 0);
            if (aborted) break;
            res.score = s;
            res.depth_reached = d;
            res.total_nodes = nodes;
            TTEntry& te = tt[b.hash & TT_MASK];
            if (te.key == b.hash && te.best != 255) res.best_move = te.best;
            if (s > WIN_SCORE - 1000) { res.solved_win = true; break; }
            if (s < -(WIN_SCORE - 1000)) { res.solved_loss = true; break; }
        }
        return res;
    }
};

// Exact brute-force solver for very small boards (n <= 6) with full move generation
static int exact_solve(Board& b, int alpha, int beta, uint64_t& nodes, uint64_t limit, int ply) {
    if (++nodes >= limit) return 999; // aborted
    if (b.last_winner != 0) return -1;
    if (b.stones == b.N * b.N) return 0;

    TTEntry& te = tt[b.hash & TT_MASK];
    int orig_alpha = alpha;
    if (te.key == b.hash && te.flag != 0) {
        if (te.flag == 1) return te.score;
        if (te.flag == 2 && te.score >= beta) return te.score;
        if (te.flag == 3 && te.score <= alpha) return te.score;
    }

    int sz = b.N * b.N;
    int my = b.side, opp = 3 - my;
    vector<int> opp_wins;
    vector<pair<int, int>> moves;
    moves.reserve(sz);

    for (int i = 0; i < sz; ++i) {
        if (b.cells[i] != 0) continue;
        auto ms = b.analyze_cell(i, my);
        if (ms.fives) {
            te.key = b.hash; te.score = 1; te.depth = 100; te.flag = 1; te.best = (uint8_t)i;
            return 1;
        }
        auto os = b.analyze_cell(i, opp);
        if (os.fives) opp_wins.push_back(i);
        int prio = ms.score() + os.score();
        int r = i / b.N, c = i % b.N, mid = b.N / 2;
        prio -= (abs(r - mid) + abs(c - mid));
        moves.push_back({prio, i});
    }
    if (!opp_wins.empty()) {
        if (opp_wins.size() >= 2) {
            te.key = b.hash; te.score = -1; te.depth = 100; te.flag = 1; te.best = (uint8_t)opp_wins[0];
            return -1;
        }
        moves.clear();
        moves.push_back({1000, opp_wins[0]});
    } else {
        sort(moves.begin(), moves.end(), [](auto& a, auto& b) { return a.first > b.first; });
    }

    int best = -2;
    int best_m = moves[0].second;
    for (auto& [_, m] : moves) {
        b.place(m);
        int sc = exact_solve(b, -beta, -alpha, nodes, limit, ply + 1);
        b.undo(m);
        if (sc == 999 || sc == -999) return 999;
        sc = -sc;
        if (sc > best) { best = sc; best_m = m; }
        if (sc > alpha) alpha = sc;
        if (alpha >= beta) break;
    }

    te.key = b.hash;
    te.score = best;
    te.depth = 100;
    te.best = (uint8_t)best_m;
    if (best <= orig_alpha) te.flag = 3;
    else if (best >= beta) te.flag = 2;
    else te.flag = 1;
    return best;
}

static string coord(int idx, int N) {
    int r = idx / N, c = idx % N;
    char col = (char)('A' + c);
    return string(1, col) + to_string(r + 1);
}

int main(int argc, char** argv) {
    init_tables();
    init_zobrist();

    string mode = (argc > 1) ? argv[1] : "heatmap";

    if (mode == "small") {
        // Test small boards N = 5, 6 (exact!)
        for (int N : {5, 6}) {
            cout << "=== Exact Solve on " << N << "x" << N << " Freestyle (5-in-a-row) ===\n";
            int half = (N + 1) / 2;
            for (int r = 0; r < half; ++r) {
                for (int c = 0; c <= r; ++c) {
                    clear_tt();
                    Board b;
                    b.init(N);
                    b.place(r * N + c);
                    uint64_t nodes = 0;
                    int val_w = exact_solve(b, -1, 1, nodes, 50000000ULL, 1);
                    if (val_w == 999) {
                        cout << "  " << coord(r * N + c, N) << ": TIMEOUT (" << nodes << " nodes)\n";
                    } else {
                        int val_b = -val_w;
                        string s = (val_b == 1) ? "BLACK_WIN" : (val_b == 0 ? "DRAW" : "WHITE_WIN");
                        cout << "  " << coord(r * N + c, N) << " (" << r << "," << c << "): " << s
                             << " (" << nodes << " nodes)\n";
                    }
                }
            }
        }
        return 0;
    }

    if (mode == "heatmap") {
        int max_depth = (argc > 2) ? stoi(argv[2]) : 8;
        uint64_t limit = (argc > 3) ? stoull(argv[3]) : 2500000ULL;
        int width = (argc > 4) ? stoi(argv[4]) : 16;
        cout << "=== 15x15 Freestyle Gomoku: 36 Inequivalent First Moves ===\n";
        cout << "Config: max_depth=" << max_depth << ", node_limit=" << limit << ", width=" << width << "\n";
        cout << "Score shown is from BLACK perspective (+ = Black better, - = White better)\n\n";

        int grid[8][8];
        int reply[8][8];
        string tag[8][8];

        auto t0 = chrono::steady_clock::now();
        for (int r = 0; r < 8; ++r) {
            for (int c = 0; c <= r; ++c) {
                clear_tt();
                Searcher S;
                S.b.init(15);
                S.b.place(r * 15 + c);
                auto res = S.search_position(max_depth, limit, width);
                int black_score = -res.score; // side to move is White
                grid[r][c] = black_score;
                reply[r][c] = res.best_move;
                string st;
                if (res.solved_loss) st = "BWIN!";
                else if (res.solved_win) st = "WWIN!";
                else st = to_string(black_score);
                tag[r][c] = st;
                cout << "  (" << r << "," << c << ") " << setw(3) << coord(r * 15 + c, 15)
                     << " -> BlackScore=" << setw(9) << st
                     << "  depth=" << res.depth_reached
                     << "  bestWhite=" << (res.best_move >= 0 ? coord(res.best_move, 15) : "?")
                     << "  nodes=" << res.total_nodes << "\n" << flush;
            }
        }
        auto t1 = chrono::steady_clock::now();
        double secs = chrono::duration<double>(t1 - t0).count();

        cout << "\n=== Triangular Heatmap (Black perspective, r=0 corner, r=7 center) ===\n";
        cout << "     ";
        for (int c = 0; c < 8; ++c) cout << setw(9) << (string(1, (char)('A' + c)));
        cout << "\n";
        for (int r = 0; r < 8; ++r) {
            cout << setw(4) << (r + 1) << " ";
            for (int c = 0; c <= r; ++c) {
                cout << setw(9) << tag[r][c];
            }
            cout << "\n";
        }
        cout << "\nElapsed: " << fixed << setprecision(2) << secs << " s\n";
        return 0;
    }

    if (mode == "probe") {
        // Deeper probe on a single first move (r, c)
        int r = stoi(argv[2]), c = stoi(argv[3]);
        int max_depth = (argc > 4) ? stoi(argv[4]) : 14;
        uint64_t limit = (argc > 5) ? stoull(argv[5]) : 20000000ULL;
        int width = (argc > 6) ? stoi(argv[6]) : 14;
        clear_tt();
        Searcher S;
        S.b.init(15);
        S.b.place(r * 15 + c);
        cout << "=== Deep Probe: Black plays " << coord(r * 15 + c, 15) << " (" << r << "," << c << ") ===\n";
        // Print score at each depth
        S.max_width = width;
        S.nodes = 0;
        S.node_limit = limit;
        S.aborted = false;
        for (int d = 1; d <= max_depth; ++d) {
            auto t0 = chrono::steady_clock::now();
            int s = S.negamax(d, -INF, INF, 0);
            auto t1 = chrono::steady_clock::now();
            double secs = chrono::duration<double>(t1 - t0).count();
            if (S.aborted) { cout << "  depth " << d << ": ABORTED at " << S.nodes << " nodes\n"; break; }
            TTEntry& te = tt[S.b.hash & TT_MASK];
            string bm = (te.key == S.b.hash && te.best != 255) ? coord(te.best, 15) : "?";
            // Extract short PV
            vector<string> pv;
            Board copy = S.b;
            for (int k = 0; k < 12; ++k) {
                TTEntry& e = tt[copy.hash & TT_MASK];
                if (e.key != copy.hash || e.best == 255 || copy.cells[e.best] != 0) break;
                pv.push_back(coord(e.best, 15));
                copy.place(e.best);
                if (copy.last_winner != 0) break;
            }
            cout << "  d=" << setw(2) << d << "  BlackScore=" << setw(9) << (-s)
                 << "  bestW=" << setw(3) << bm
                 << "  nodes=" << setw(9) << S.nodes
                 << "  time=" << fixed << setprecision(2) << secs << "s  PV: ";
            for (auto& p : pv) cout << p << " ";
            cout << "\n" << flush;
            if (s > WIN_SCORE - 1000 || s < -(WIN_SCORE - 1000)) break;
        }
        return 0;
    }

    return 0;
}
