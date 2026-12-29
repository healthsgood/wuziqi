// Deep attack & defense laboratory for the infinite strip S_5 = Z x {0..4}
// (simulated on 5 x L, L = 19, 25; Freestyle Gomoku 5+ wins).
// Part 1: Strong tactical AB+PVS+TT+VCF self-play & deep evaluation for y = 0, 1, 2.
// Part 2: Brutal attacker vs simple candidate REACTIVE Draw strategies:
//         - Rule A: greedy_ES (minimize sum 2^b on unblocked windows)
//         - Rule B: 1D horizontal pairing + override on V/D 3-or-4!
//         - Rule C: mirror/offset rule!
// Part 3: Check if ANY Black strategy wins by pure horizontal open-3 + V/D 4 double threat!
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <random>
#include <vector>
using namespace std;

static const int W = 5;
static const int MAXL = 31, MAXN = W * MAXL;
int L, N;
uint8_t bd[MAXN]; // 0 empty, 1 Black, 2 White
uint64_t ZOB[2][MAXN], cur_hash = 0;
uint64_t nodes = 0;
bool stop_flag = false;
chrono::steady_clock::time_point deadline;

struct TTEntry {
    uint64_t key;
    int16_t score;
    int8_t depth;
    uint8_t flag;
    int16_t best;
};
const size_t TT_SIZE = 1 << 22; // 4M entries (~64MB)
vector<TTEntry> tt(TT_SIZE);

struct WinInfo { int cells[5]; uint8_t dir; }; // dir: 0=H,1=V,2=D1,3=D2
vector<WinInfo> wins;
vector<vector<int>> cw;
int wc[2][512];

const int DR[4] = {0, 1, 1, 1};
const int DC[4] = {1, 0, 1, -1};
const int INF = 30000, WIN_SC = 25000;

inline bool inb(int r, int c) { return r >= 0 && r < W && c >= 0 && c < L; }
inline int idx(int r, int c) { return r * L + c; }

void init_s5(int l) {
    L = l; N = W * L;
    memset(bd, 0, sizeof(bd));
    cur_hash = 0;
    mt19937_64 rng(0x5f3759dfULL ^ l);
    for (int i = 0; i < N; ++i) { ZOB[0][i] = rng(); ZOB[1][i] = rng(); }
    wins.clear(); cw.assign(N, {});
    for (int r = 0; r < W; ++r)
        for (int c = 0; c < L; ++c)
            for (int d = 0; d < 4; ++d) {
                int r4 = r + DR[d]*4, c4 = c + DC[d]*4;
                if (!inb(r4, c4)) continue;
                WinInfo wi{{}, (uint8_t)d};
                int id = (int)wins.size();
                for (int k = 0; k < 5; ++k) {
                    int ci = idx(r + DR[d]*k, c + DC[d]*k);
                    wi.cells[k] = ci;
                    cw[ci].push_back(id);
                }
                wins.push_back(wi);
            }
    memset(wc, 0, sizeof(wc));
    memset(tt.data(), 0, tt.size() * sizeof(TTEntry));
}

inline void place(int ci, int p) {
    bd[ci] = p + 1; cur_hash ^= ZOB[p][ci];
    for (int w : cw[ci]) wc[p][w]++;
}
inline void unplace(int ci, int p) {
    bd[ci] = 0; cur_hash ^= ZOB[p][ci];
    for (int w : cw[ci]) wc[p][w]--;
}
inline bool just_won(int ci, int p) {
    for (int w : cw[ci]) if (wc[p][w] >= 5) return true;
    return false;
}

// Sharp S_5 pattern evaluator: gives huge weight to horizontal open-3s (can become open-4!)
// and exact threats (4s, open-3s, live-2s).
int eval_s5(int stm) {
    int opp = 1 - stm;
    int s4 = 0, o4 = 0;
    int s_h3_open = 0, o_h3_open = 0;
    int sc = 0;
    const int H_WT[5] = {0, 3, 24, 180, 2000};
    const int VD_WT[5] = {0, 2, 14, 120, 1800};
    for (size_t i = 0; i < wins.size(); ++i) {
        int cs = wc[stm][i], co = wc[opp][i];
        if (cs && co) continue;
        bool isH = (wins[i].dir == 0);
        if (cs) {
            if (cs >= 4) s4++;
            sc += isH ? H_WT[cs] : VD_WT[cs];
            if (isH && cs == 3) {
                // Check if both ends of the 3-block are open (potential open-4)
                int c0 = wins[i].cells[0] % L;
                int c4 = wins[i].cells[4] % L;
                int r = wins[i].cells[0] / L;
                if (c0 > 0 && bd[idx(r, c0 - 1)] == 0 && c4 + 1 < L && bd[idx(r, c4 + 1)] == 0) {
                    if (bd[wins[i].cells[0]] == 0 && bd[wins[i].cells[4]] == 0) s_h3_open++;
                }
            }
        } else if (co) {
            if (co >= 4) o4++;
            sc -= isH ? H_WT[co] : VD_WT[co];
            if (isH && co == 3) {
                int c0 = wins[i].cells[0] % L;
                int c4 = wins[i].cells[4] % L;
                int r = wins[i].cells[0] / L;
                if (c0 > 0 && bd[idx(r, c0 - 1)] == 0 && c4 + 1 < L && bd[idx(r, c4 + 1)] == 0) {
                    if (bd[wins[i].cells[0]] == 0 && bd[wins[i].cells[4]] == 0) o_h3_open++;
                }
            }
        }
    }
    if (s4 > 0) return WIN_SC - 10;
    if (o4 >= 2) return -(WIN_SC - 20);
    // Double open horizontal 3 is crushing if no opp 4!
    sc += s_h3_open * 220 - o_h3_open * 260;
    if (o4 == 1) sc -= 150;
    return sc;
}

int prio(int ci, int stm) {
    int opp = 1 - stm;
    int s = 0, o4 = 0, s3 = 0, o3 = 0;
    for (int w : cw[ci]) {
        int cs = wc[stm][w], co = wc[opp][w];
        if (cs && co) continue;
        if (cs == 4) return 2000000;
        if (co == 4) o4++;
        if (cs == 3 && !co) s3++;
        if (co == 3 && !cs) o3++;
        int m = (wins[w].dir == 0) ? 2 : 1;
        if (!co) s += m * (cs == 0 ? 1 : cs == 1 ? 6 : cs == 2 ? 32 : 260);
        if (!cs) s += m * (co == 0 ? 1 : co == 1 ? 5 : co == 2 ? 28 : 220);
    }
    if (o4) s += 1000000;
    if (s3 >= 2) s += 80000;
    if (o3 >= 2) s += 60000;
    return s;
}

// Check if `ci` makes a 4 (for VCF search)
bool is_four_move(int ci, int p) {
    int opp = 1 - p;
    for (int w : cw[ci]) if (wc[p][w] == 3 && wc[opp][w] == 0) return true;
    return false;
}

// Exact VCF search (sound!): returns winning move if p has a forced win by 4s within max_ply
int vcf_search(int p, int max_ply) {
    if ((++nodes & 4095) == 0 && chrono::steady_clock::now() >= deadline) { stop_flag = true; return -1; }
    int opp = 1 - p;
    // Immediate win?
    for (size_t i = 0; i < wins.size(); ++i)
        if (wc[p][i] == 4 && wc[opp][i] == 0)
            for (int k = 0; k < 5; ++k)
                if (bd[wins[i].cells[k]] == 0) return wins[i].cells[k];
    // Opponent has immediate win?
    int oblock = -1, on = 0;
    for (size_t i = 0; i < wins.size(); ++i)
        if (wc[opp][i] == 4 && wc[p][i] == 0)
            for (int k = 0; k < 5; ++k) {
                int c = wins[i].cells[k];
                if (bd[c] == 0 && c != oblock) { oblock = c; on++; }
            }
    if (on >= 2) return -1;
    if (max_ply <= 0) return -1;
    if (on == 1) {
        if (!is_four_move(oblock, p)) return -1;
        place(oblock, p);
        // count win squares
        int ws[4], nw = 0;
        for (int w : cw[oblock]) if (wc[p][w] == 4 && wc[opp][w] == 0)
            for (int k = 0; k < 5; ++k) {
                int c = wins[w].cells[k];
                if (bd[c] == 0 && (nw == 0 || ws[0] != c)) ws[nw++] = c;
            }
        bool ok = (nw >= 2);
        if (nw == 1) {
            place(ws[0], opp);
            ok = (vcf_search(p, max_ply - 2) >= 0);
            unplace(ws[0], opp);
        }
        unplace(oblock, p);
        return ok ? oblock : -1;
    }
    // Try all 4-creating moves
    int cands[MAXN], nc = 0;
    for (int ci = 0; ci < N; ++ci)
        if (bd[ci] == 0 && is_four_move(ci, p)) cands[nc++] = ci;
    for (int i = 0; i < nc; ++i) {
        int m = cands[i];
        place(m, p);
        int ws[4], nw = 0;
        for (int w : cw[m]) if (wc[p][w] == 4 && wc[opp][w] == 0)
            for (int k = 0; k < 5; ++k) {
                int c = wins[w].cells[k];
                if (bd[c] == 0) {
                    bool dup = false;
                    for (int j = 0; j < nw; ++j) if (ws[j] == c) dup = true;
                    if (!dup && nw < 4) ws[nw++] = c;
                }
            }
        bool ok = (nw >= 2);
        if (nw == 1) {
            place(ws[0], opp);
            ok = (vcf_search(p, max_ply - 2) >= 0);
            unplace(ws[0], opp);
        }
        unplace(m, p);
        if (stop_flag) return -1;
        if (ok) return m;
    }
    return -1;
}

int gen_moves(int stm, int* out, int max_k) {
    int opp = 1 - stm;
    uint8_t seen[MAXN] = {};
    int nb = 0;
    for (size_t i = 0; i < wins.size(); ++i) {
        int cs = wc[stm][i], co = wc[opp][i];
        if (cs == 4 && !co)
            for (int k = 0; k < 5; ++k) if (bd[wins[i].cells[k]] == 0) { out[0] = wins[i].cells[k]; return 1; }
        if (co == 4 && !cs)
            for (int k = 0; k < 5; ++k) {
                int c = wins[i].cells[k];
                if (bd[c] == 0 && !seen[c]) { seen[c] = 1; out[nb++] = c; }
            }
    }
    if (nb > 0) return nb;
    // Check if opp has horizontal open-3! If so, include ALL blocking moves along that line + high-prio moves
    pair<int,int> cands[MAXN]; int nc = 0;
    for (int r = 0; r < W; ++r)
        for (int c = 0; c < L; ++c) {
            int ci = idx(r, c); if (bd[ci]) continue;
            bool near = false;
            for (int dr = -2; dr <= 2 && !near; ++dr) {
                int nr = r + dr; if (nr < 0 || nr >= W) continue;
                for (int dc = -2; dc <= 2; ++dc) {
                    int nc2 = c + dc; if (nc2 < 0 || nc2 >= L) continue;
                    if (bd[idx(nr, nc2)]) { near = true; break; }
                }
            }
            if (!near) continue;
            cands[nc++] = {prio(ci, stm), ci};
        }
    if (!nc) { out[0] = idx(2, L / 2); return 1; }
    int k = min(nc, max_k);
    partial_sort(cands, cands + k, cands + nc, [](const auto& a, const auto& b){ return a.first > b.first; });
    for (int i = 0; i < k; ++i) out[i] = cands[i].second;
    return k;
}

int ab(int depth, int alpha, int beta, int stm, int ply, int max_k, bool use_vcf) {
    if ((++nodes & 4095) == 0 && chrono::steady_clock::now() >= deadline) { stop_flag = true; return 0; }
    // Immediate win?
    int opp = 1 - stm;
    for (size_t i = 0; i < wins.size(); ++i)
        if (wc[stm][i] == 4 && wc[opp][i] == 0) return WIN_SC - ply;
    if (use_vcf && depth <= 2 && depth >= 0 && ply <= 10) {
        int vm = vcf_search(stm, 9);
        if (stop_flag) return 0;
        if (vm >= 0) return WIN_SC - ply - 2;
    }
    if (depth <= 0) return eval_s5(stm);

    int orig_a = alpha;
    TTEntry& te = tt[cur_hash & (TT_SIZE - 1)];
    int ttm = -1;
    if (te.flag && te.key == cur_hash) {
        ttm = te.best;
        if (te.depth >= depth) {
            int sc = te.score;
            if (sc > WIN_SC - 200) sc -= ply; else if (sc < -WIN_SC + 200) sc += ply;
            if (te.flag == 1) return sc;
            if (te.flag == 2 && sc >= beta) return sc;
            if (te.flag == 3 && sc <= alpha) return sc;
        }
    }
    int moves[64];
    int nm = gen_moves(stm, moves, max_k);
    if (ttm >= 0 && nm > 1)
        for (int i = 1; i < nm; ++i) if (moves[i] == ttm) { swap(moves[0], moves[i]); break; }

    int best = -INF, bm = moves[0];
    for (int i = 0; i < nm; ++i) {
        int m = moves[i];
        place(m, stm);
        int sc;
        if (just_won(m, stm)) sc = WIN_SC - ply;
        else if (i == 0) sc = -ab(depth - 1, -beta, -alpha, opp, ply + 1, max_k, use_vcf);
        else {
            sc = -ab(depth - 1, -alpha - 1, -alpha, opp, ply + 1, max_k, use_vcf);
            if (!stop_flag && sc > alpha && sc < beta)
                sc = -ab(depth - 1, -beta, -alpha, opp, ply + 1, max_k, use_vcf);
        }
        unplace(m, stm);
        if (stop_flag) return 0;
        if (sc > best) { best = sc; bm = m; }
        if (best > alpha) alpha = best;
        if (alpha >= beta) break;
    }
    if (!stop_flag) {
        int store = best;
        if (store > WIN_SC - 200) store += ply; else if (store < -WIN_SC + 200) store -= ply;
        te = {cur_hash, (int16_t)store, (int8_t)depth, (uint8_t)(best <= orig_a ? 3 : best >= beta ? 2 : 1), (int16_t)bm};
    }
    return best;
}

int best_ab_move(int stm, double secs, int max_k, int& out_sc, int& out_d, bool use_vcf = true) {
    nodes = 0; stop_flag = false;
    deadline = chrono::steady_clock::now() + chrono::milliseconds((int)(secs * 1000));
    int last_sc = 0, last_d = 0, last_m = -1;
    for (int d = 1; d <= 30; ++d) {
        int sc = ab(d, -INF, INF, stm, 0, max_k, use_vcf);
        if (stop_flag) break;
        last_sc = sc; last_d = d;
        TTEntry& te = tt[cur_hash & (TT_SIZE - 1)];
        if (te.key == cur_hash) last_m = te.best;
        if (abs(sc) > WIN_SC - 200) break;
    }
    if (last_m < 0) {
        int mv[64]; gen_moves(stm, mv, max_k); last_m = mv[0];
    }
    out_sc = last_sc; out_d = last_d;
    return last_m;
}

// Simple candidate reactive defender A: greedy ES (min sum 2^b over unblocked windows)
int def_greedy_es(int stm) {
    int opp = 1 - stm;
    // Block immediate 4 / win first
    for (size_t i = 0; i < wins.size(); ++i)
        if (wc[stm][i] == 4 && !wc[opp][i])
            for (int k = 0; k < 5; ++k) if (bd[wins[i].cells[k]] == 0) return wins[i].cells[k];
    for (size_t i = 0; i < wins.size(); ++i)
        if (wc[opp][i] == 4 && !wc[stm][i])
            for (int k = 0; k < 5; ++k) if (bd[wins[i].cells[k]] == 0) return wins[i].cells[k];
    int best = 1e9, bm = -1;
    for (int ci = 0; ci < N; ++ci) {
        if (bd[ci]) continue;
        // Delta ES saved by blocking ci (negative = better)
        int saved = 0;
        for (int w : cw[ci]) if (!wc[stm][w]) saved += (1 << wc[opp][w]);
        int score = -saved;
        if (score < best) { best = score; bm = ci; }
    }
    return bm;
}

// Simple candidate reactive defender B:
// Whenever opponent has an unblocked horizontal window with >= 2 stones, block its center/open end;
// otherwise prioritize row 2 (which kills 1V+1D1+1D2+5H at once!) minimizing ES.
int def_row2_es(int stm) {
    int opp = 1 - stm;
    for (size_t i = 0; i < wins.size(); ++i)
        if (wc[stm][i] == 4 && !wc[opp][i])
            for (int k = 0; k < 5; ++k) if (bd[wins[i].cells[k]] == 0) return wins[i].cells[k];
    for (size_t i = 0; i < wins.size(); ++i)
        if (wc[opp][i] == 4 && !wc[stm][i])
            for (int k = 0; k < 5; ++k) if (bd[wins[i].cells[k]] == 0) return wins[i].cells[k];
    int best = -1, bm = -1;
    for (int ci = 0; ci < N; ++ci) {
        if (bd[ci]) continue;
        int saved = 0;
        for (int w : cw[ci]) if (!wc[stm][w]) {
            int wt = (1 << wc[opp][w]);
            if (wins[w].dir == 0 && wc[opp][w] >= 2) wt *= 3;
            saved += wt;
        }
        if ((ci / L) == 2) saved += 1; // tie-break toward row 2
        if (saved > best) { best = saved; bm = ci; }
    }
    return bm;
}

void play_match(const string& name, int l, int r0, int (*def_fn)(int), int max_plies, double atk_secs) {
    init_s5(l);
    int c0 = l / 2;
    place(idx(r0, c0), 0);
    vector<pair<int,int>> moves = {{r0, c0}};
    int winner = -1;
    int last_atk_sc = 0, last_d = 0;
    for (int ply = 1; ply < max_plies; ++ply) {
        int stm = ply % 2;
        int m;
        if (stm == 0) {
            m = best_ab_move(0, atk_secs, 16, last_atk_sc, last_d, true);
        } else {
            m = def_fn ? def_fn(1) : best_ab_move(1, atk_secs, 16, last_atk_sc, last_d, true);
        }
        if (m < 0 || bd[m]) break;
        place(m, stm);
        moves.push_back({m / L, m % L});
        if (just_won(m, stm)) { winner = stm; break; }
    }
    cout << name << " (5x" << l << ", y=" << r0 << "): "
         << (winner == 0 ? "BLACK WON!" : winner == 1 ? "WHITE WON!" : "DRAW/OPEN")
         << " at ply=" << moves.size() << " (last_d=" << last_d << ", sc=" << last_atk_sc << ")" << endl;
    if (winner == 0) {
        cout << "  GAME: ";
        for (size_t i = 0; i < moves.size(); ++i)
            cout << (i%2==0?"B":"W") << "(" << moves[i].first << "," << moves[i].second << ") ";
        cout << endl;
    }
}

int main() {
    cout << "=== ATTACKING S_5 (5 x 19) ===" << endl;
    // 1) Deep evaluation of y=0,1,2 with VCF-enabled AB
    for (int r : {0, 1, 2}) {
        init_s5(19);
        place(idx(r, 9), 0);
        int sc, d;
        int bm = best_ab_move(1, 10.0, 14, sc, d, true);
        cout << "DEEP S_5 y=" << r << " | d=" << d << " | B_EV=" << -sc
             << " | 2.W=(" << bm/L << "," << bm%L << ") | nodes=" << (nodes/1000) << "K" << endl;
    }
    // 2) Brutal AB+VCF Black attacker vs simple reactive White defenders!
    cout << "\n=== BRUTAL BLACK vs SIMPLE REACTIVE WHITE (5 x 19, 32 plies) ===" << endl;
    for (int r : {0, 1, 2}) play_match("greedy_ES", 19, r, def_greedy_es, 36, 0.8);
    for (int r : {0, 1, 2}) play_match("row2_ES  ", 19, r, def_row2_es,   36, 0.8);
    // 3) AB+VCF self-play (best Black vs best White)
    cout << "\n=== AB+VCF SELF-PLAY (5 x 19, 36 plies, 0.8s/move) ===" << endl;
    for (int r : {0, 1, 2}) play_match("SELFPLAY ", 19, r, nullptr, 36, 0.8);
    return 0;
}
