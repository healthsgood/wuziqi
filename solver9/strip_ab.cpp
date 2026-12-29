// Fast Freestyle Gomoku (5+ in a row) Alpha-Beta + PVS + TT explorer
// specifically for rectangular strips W x L (simulating infinite strips S_W = Z x {0..W-1}),
// since Rapfi does not support rectangular boards or wall stones.
// NOTE: Heuristic search for scientific exploration ONLY — NOT a formal proof!
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <random>
#include <vector>
using namespace std;

static const int MAXW = 12, MAXL = 25, MAXN = MAXW * MAXL;
int W, L, N;
uint8_t bd[MAXN]; // 0 empty, 1 Black, 2 White
uint64_t ZOB[2][MAXN];
uint64_t cur_hash = 0;
uint64_t nodes = 0;
bool stop_flag = false;
chrono::steady_clock::time_point deadline;

struct TTEntry {
    uint64_t key;
    int16_t score;
    int8_t depth;
    uint8_t flag; // 0 empty, 1 exact, 2 lower, 3 upper
    int16_t best;
};
const size_t TT_SIZE = 1 << 21; // 2M entries (~32MB)
vector<TTEntry> tt(TT_SIZE);

const int DR[4] = {0, 1, 1, 1};
const int DC[4] = {1, 0, 1, -1};
const int INF = 30000;
const int WIN_SCORE = 25000;

inline bool inb(int r, int c) { return r >= 0 && r < W && c >= 0 && c < L; }
inline int idx(int r, int c) { return r * L + c; }

// Precompute windows containing each cell
struct WinInfo { int cells[5]; };
vector<WinInfo> wins;
vector<vector<int>> cell_wins;
// For fast incremental win/eval: track count of B and W in each window
int win_cnt[2][4096];

void init_board(int w, int l) {
    W = w; L = l; N = W * L;
    memset(bd, 0, sizeof(bd));
    cur_hash = 0;
    mt19937_64 rng(0x123456789abcdefULL ^ (w * 1009 + l));
    for (int i = 0; i < N; ++i) {
        ZOB[0][i] = rng();
        ZOB[1][i] = rng();
    }
    wins.clear();
    cell_wins.assign(N, {});
    for (int r = 0; r < W; ++r) {
        for (int c = 0; c < L; ++c) {
            for (int d = 0; d < 4; ++d) {
                int r4 = r + DR[d]*4, c4 = c + DC[d]*4;
                if (!inb(r4, c4)) continue;
                WinInfo wi;
                int id = (int)wins.size();
                for (int k = 0; k < 5; ++k) {
                    int ci = idx(r + DR[d]*k, c + DC[d]*k);
                    wi.cells[k] = ci;
                    cell_wins[ci].push_back(id);
                }
                wins.push_back(wi);
            }
        }
    }
    memset(win_cnt, 0, sizeof(win_cnt));
    memset(tt.data(), 0, tt.size() * sizeof(TTEntry));
}

inline void place(int ci, int p) {
    bd[ci] = p + 1;
    cur_hash ^= ZOB[p][ci];
    for (int wid : cell_wins[ci]) win_cnt[p][wid]++;
}
inline void unplace(int ci, int p) {
    bd[ci] = 0;
    cur_hash ^= ZOB[p][ci];
    for (int wid : cell_wins[ci]) win_cnt[p][wid]--;
}

inline bool just_won(int ci, int p) {
    for (int wid : cell_wins[ci]) if (win_cnt[p][wid] >= 5) return true;
    return false;
}

// Fast heuristic evaluation from POV of side to move `stm` (0=B, 1=W)
const int WT_SELF[6] = {0, 2, 18, 160, 1800, WIN_SCORE};
const int WT_OPP[6]  = {0, 1, 14, 120, 1400, WIN_SCORE};

int evaluate(int stm) {
    int opp = 1 - stm;
    int score = 0;
    int self_fours = 0, opp_fours = 0;
    for (size_t i = 0; i < wins.size(); ++i) {
        int cs = win_cnt[stm][i], co = win_cnt[opp][i];
        if (cs > 0 && co > 0) continue;
        if (cs > 0) {
            if (cs >= 4) self_fours++;
            score += WT_SELF[cs];
        } else if (co > 0) {
            if (co >= 4) opp_fours++;
            score -= WT_OPP[co];
        }
    }
    // Tempo bonus: if stm has a 4, stm wins immediately!
    if (self_fours > 0) return WIN_SCORE - 10;
    if (opp_fours >= 2) return -(WIN_SCORE - 20);
    return score;
}

// Exact immediate threat score for candidate ordering
int move_priority(int ci, int stm) {
    int opp = 1 - stm;
    int s = 0, s4 = 0, o4 = 0, s3 = 0, o3 = 0;
    for (int wid : cell_wins[ci]) {
        int cs = win_cnt[stm][wid], co = win_cnt[opp][wid];
        if (cs > 0 && co > 0) continue;
        if (cs == 4) return 1000000; // immediate win
        if (co == 4) o4++;
        if (cs == 3 && co == 0) s3++;
        if (co == 3 && cs == 0) o3++;
        if (co == 0) s += (cs == 0 ? 1 : cs == 1 ? 6 : cs == 2 ? 35 : 300);
        if (cs == 0) s += (co == 0 ? 1 : co == 1 ? 5 : co == 2 ? 30 : 250);
    }
    if (o4) s += 500000;
    if (s3 >= 2) s += 50000;
    if (o3 >= 2) s += 40000;
    // Slight preference toward center
    int r = ci / L, c = ci % L;
    s += 3 - abs(c - L / 2) / 3;
    return s;
}

int gen_moves(int stm, int* out, int max_k) {
    int opp = 1 - stm;
    // Check immediate winning move or forced block of opp 4
    int win_m = -1;
    int blocks[16], nb = 0;
    uint8_t seen[MAXN] = {};
    for (size_t i = 0; i < wins.size(); ++i) {
        int cs = win_cnt[stm][i], co = win_cnt[opp][i];
        if (cs == 4 && co == 0) {
            for (int k = 0; k < 5; ++k) {
                int c = wins[i].cells[k];
                if (bd[c] == 0) { out[0] = c; return 1; }
            }
        }
        if (co == 4 && cs == 0) {
            for (int k = 0; k < 5; ++k) {
                int c = wins[i].cells[k];
                if (bd[c] == 0 && !seen[c]) { seen[c] = 1; blocks[nb++] = c; }
            }
        }
    }
    if (nb > 0) {
        for (int i = 0; i < nb; ++i) out[i] = blocks[i];
        return nb;
    }
    // Collect empty cells within Chebyshev distance 2 of any stone
    pair<int, int> cands[MAXN];
    int nc = 0;
    for (int r = 0; r < W; ++r) {
        for (int c = 0; c < L; ++c) {
            int ci = idx(r, c);
            if (bd[ci] != 0) continue;
            bool near = false;
            for (int dr = -2; dr <= 2 && !near; ++dr) {
                int nr = r + dr; if (nr < 0 || nr >= W) continue;
                for (int dc = -2; dc <= 2; ++dc) {
                    int ncc = c + dc; if (ncc < 0 || ncc >= L) continue;
                    if (bd[idx(nr, ncc)] != 0) { near = true; break; }
                }
            }
            if (!near) continue;
            cands[nc++] = {move_priority(ci, stm), ci};
        }
    }
    if (nc == 0) {
        out[0] = idx(W / 2, L / 2);
        return 1;
    }
    int k = min(nc, max_k);
    partial_sort(cands, cands + k, cands + nc, [](const auto& a, const auto& b){ return a.first > b.first; });
    for (int i = 0; i < k; ++i) out[i] = cands[i].second;
    return k;
}

int ab(int depth, int alpha, int beta, int stm, int ply, int max_k) {
    if ((++nodes & 4095) == 0 && chrono::steady_clock::now() >= deadline) {
        stop_flag = true;
        return 0;
    }
    if (depth <= 0) return evaluate(stm);

    int orig_alpha = alpha;
    TTEntry& te = tt[cur_hash & (TT_SIZE - 1)];
    int tt_move = -1;
    if (te.flag != 0 && te.key == cur_hash) {
        tt_move = te.best;
        if (te.depth >= depth) {
            int sc = te.score;
            if (sc > WIN_SCORE - 200) sc -= ply;
            else if (sc < -WIN_SCORE + 200) sc += ply;
            if (te.flag == 1) return sc;
            if (te.flag == 2 && sc >= beta) return sc;
            if (te.flag == 3 && sc <= alpha) return sc;
        }
    }

    int moves[64];
    int nm = gen_moves(stm, moves, max_k);
    if (tt_move >= 0 && nm > 1) {
        for (int i = 1; i < nm; ++i) {
            if (moves[i] == tt_move) { swap(moves[0], moves[i]); break; }
        }
    }

    int best_score = -INF;
    int best_move = moves[0];
    for (int i = 0; i < nm; ++i) {
        int m = moves[i];
        place(m, stm);
        int sc;
        if (just_won(m, stm)) {
            sc = WIN_SCORE - ply;
        } else {
            if (i == 0) sc = -ab(depth - 1, -beta, -alpha, 1 - stm, ply + 1, max_k);
            else {
                sc = -ab(depth - 1, -alpha - 1, -alpha, 1 - stm, ply + 1, max_k);
                if (!stop_flag && sc > alpha && sc < beta)
                    sc = -ab(depth - 1, -beta, -alpha, 1 - stm, ply + 1, max_k);
            }
        }
        unplace(m, stm);
        if (stop_flag) return 0;
        if (sc > best_score) {
            best_score = sc;
            best_move = m;
        }
        if (best_score > alpha) alpha = best_score;
        if (alpha >= beta) break;
    }
    if (!stop_flag) {
        int store = best_score;
        if (store > WIN_SCORE - 200) store += ply;
        else if (store < -WIN_SCORE + 200) store -= ply;
        te.key = cur_hash;
        te.score = (int16_t)store;
        te.depth = (int8_t)depth;
        te.best = (int16_t)best_move;
        te.flag = (best_score <= orig_alpha) ? 3 : (best_score >= beta) ? 2 : 1;
    }
    return best_score;
}

void probe(int w, int l, int r0, double secs, int max_k) {
    init_board(w, l);
    int c0 = l / 2;
    place(idx(r0, c0), 0); // 1.B at (r0, c0)
    nodes = 0; stop_flag = false;
    deadline = chrono::steady_clock::now() + chrono::milliseconds((int)(secs * 1000));
    int ev_even = 0, ev_odd = 0, d_even = 0, d_odd = 0, last_m = -1;
    int last_sc = 0, last_d = 0;
    for (int d = 1; d <= 30; ++d) {
        int sc = ab(d, -INF, INF, 1, 1, max_k);
        if (stop_flag) break;
        last_sc = sc; last_d = d;
        int b_ev = -sc;
        if (d % 2 == 0) { ev_even = b_ev; d_even = d; }
        else { ev_odd = b_ev; d_odd = d; }
        TTEntry& te = tt[cur_hash & (TT_SIZE - 1)];
        if (te.key == cur_hash) last_m = te.best;
        if (abs(sc) > WIN_SCORE - 200) break;
    }
    int b_ev = -last_sc;
    int mr = (last_m >= 0) ? last_m / L : -1;
    int mc = (last_m >= 0) ? last_m % L : -1;
    string tag = (b_ev > WIN_SCORE - 200) ? ("+M" + to_string(WIN_SCORE - b_ev))
               : (b_ev < -WIN_SCORE + 200) ? ("-M" + to_string(WIN_SCORE + b_ev))
               : to_string((ev_even + ev_odd) / 2);
    cout << "S_" << w << " y=" << r0
         << " | d=" << d_odd << ":" << ev_odd << " d=" << d_even << ":" << ev_even
         << " | avg=" << tag
         << " | 2.W=(" << mr << "," << mc << ")"
         << " | " << (nodes / 1000) << "K" << endl;
}

int main() {
    cout << "=== Strip Explorer v2 (parity-balanced avg of last odd+even depth, k=14) ===" << endl;
    for (int w : {5, 6, 7, 8, 9}) {
        cout << "--- W=" << w << " (L=17, 4s/row) ---" << endl;
        for (int r = 0; r <= (w - 1) / 2; ++r) {
            probe(w, 17, r, 4.0, 14);
        }
    }
    return 0;
}
