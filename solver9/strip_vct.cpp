// Fast Freestyle Gomoku (5+ in a row) tactical VCT/VCF & simple PN explorer
// for horizontal strips w x L (simulating infinite strips S_w = Z x {0..w-1}).
// NOTE: Heuristic/bounded search for exploration only — NOT a formal Lean proof.
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <vector>
using namespace std;

int W, L; // W = height (rows 0..W-1), L = width (cols 0..L-1)
// board: 0 empty, 1 attacker (Black), 2 defender (White)
uint8_t board[20][40];
uint64_t nodes_visited = 0;
uint64_t node_limit = 5000000;

struct Move { int r, c; };

inline bool inb(int r, int c) { return r >= 0 && r < W && c >= 0 && c < L; }

const int DR[4] = {0, 1, 1, 1};
const int DC[4] = {1, 0, 1, -1};

bool is_win_at(int r, int c, uint8_t p) {
    for (int d = 0; d < 4; ++d) {
        int cnt = 1;
        for (int s = 1; s < 5; ++s) {
            int nr = r + DR[d]*s, nc = c + DC[d]*s;
            if (inb(nr, nc) && board[nr][nc] == p) cnt++; else break;
        }
        for (int s = 1; s < 5; ++s) {
            int nr = r - DR[d]*s, nc = c - DC[d]*s;
            if (inb(nr, nc) && board[nr][nc] == p) cnt++; else break;
        }
        if (cnt >= 5) return true;
    }
    return false;
}

// Find all immediate winning moves for player p
vector<Move> win_moves(uint8_t p) {
    vector<Move> res;
    for (int r = 0; r < W; ++r)
        for (int c = 0; c < L; ++c)
            if (board[r][c] == 0 && is_win_at(r, c, p))
                res.push_back({r, c});
    return res;
}

// Threat classification for attacker p playing at (r,c) (assumed empty):
// Returns: 3 = win now, 2 = makes 4 (forcing 1 block, or open-4 win if >=2 win squares),
//          1 = makes open-3 (creates >=2 distinct fours next move? check exact open-3/threat),
//          0 = quiet
int eval_threat(int r, int c, uint8_t p, vector<Move>* forced_defs = nullptr) {
    board[r][c] = p;
    // Check immediate 5
    if (is_win_at(r, c, p)) {
        board[r][c] = 0;
        return 3;
    }
    // Check win moves created by (r,c) (fours)
    vector<Move> wms;
    for (int d = 0; d < 4; ++d) {
        for (int s = -4; s <= 0; ++s) {
            int er = r + DR[d]*s, ec = c + DC[d]*s;
            int e_r = er + DR[d]*4, e_c = ec + DC[d]*4;
            if (!inb(er, ec) || !inb(e_r, e_c)) continue;
            int pc = 0, em = 0; Move emv{-1,-1};
            for (int k = 0; k < 5; ++k) {
                int nr = er + DR[d]*k, nc = ec + DC[d]*k;
                if (board[nr][nc] == p) pc++;
                else if (board[nr][nc] == 0) { em++; emv = {nr, nc}; }
                else { pc = -1; break; }
            }
            if (pc == 4 && em == 1) {
                bool dup = false;
                for (auto &m : wms) if (m.r == emv.r && m.c == emv.c) { dup = true; break; }
                if (!dup) wms.push_back(emv);
            }
        }
    }
    if (!wms.empty()) {
        if (forced_defs) *forced_defs = wms;
        board[r][c] = 0;
        return (wms.size() >= 2) ? 3 : 2;
    }
    // Check open-3-like threats: empty cells that, if p plays them, create >=2 win moves (open 4!)
    vector<Move> defs;
    bool is_open3 = false;
    for (int d = 0; d < 4; ++d) {
        // Scan 6-cell windows containing (r,c) for . X X X . (or gapped . X X . X . / . X . X X .)
        // If placing p at some empty cell e inside creates an open-4 (2 distinct win cells), then it's a live-3!
        for (int s = -4; s <= 0; ++s) {
            int er = r + DR[d]*s, ec = c + DC[d]*s;
            int e_r = er + DR[d]*4, e_c = ec + DC[d]*4;
            if (!inb(er, ec) || !inb(e_r, e_c)) continue;
            // window of 5 cells: need 3 of p and 2 empty, plus BOTH ends open? Wait: general check:
            int pc = 0; vector<Move> ems;
            for (int k = 0; k < 5; ++k) {
                int nr = er + DR[d]*k, nc = ec + DC[d]*k;
                if (board[nr][nc] == p) pc++;
                else if (board[nr][nc] == 0) ems.push_back({nr, nc});
                else { pc = -1; break; }
            }
            if (pc == 3 && ems.size() == 2) {
                for (auto &cand : ems) {
                    board[cand.r][cand.c] = p;
                    // Check if cand creates >=2 fours in this direction
                    int fw = 0;
                    for (int s2 = -4; s2 <= 0; ++s2) {
                        int xr = cand.r + DR[d]*s2, xc = cand.c + DC[d]*s2;
                        int xr4 = xr + DR[d]*4, xc4 = xc + DC[d]*4;
                        if (!inb(xr, xc) || !inb(xr4, xc4)) continue;
                        int c2 = 0, e2 = 0;
                        for (int k = 0; k < 5; ++k) {
                            int nr = xr + DR[d]*k, nc = xc + DC[d]*k;
                            if (board[nr][nc] == p) c2++;
                            else if (board[nr][nc] == 0) e2++;
                            else { c2 = -1; break; }
                        }
                        if (c2 == 4 && e2 == 1) fw++;
                    }
                    board[cand.r][cand.c] = 0;
                    if (fw >= 2) {
                        is_open3 = true;
                        for (auto &m : ems) {
                            bool dup = false;
                            for (auto &q : defs) if (q.r == m.r && q.c == m.c) { dup = true; break; }
                            if (!dup) defs.push_back(m);
                        }
                        // Also add cells 1 step outside both ends of window (to block open-4 extension)
                        int br = er - DR[d], bc = ec - DC[d];
                        int ar = e_r + DR[d], ac = e_c + DC[d];
                        if (inb(br, bc) && board[br][bc] == 0) {
                            bool dup = false;
                            for (auto &q : defs) if (q.r == br && q.c == bc) { dup = true; break; }
                            if (!dup) defs.push_back({br, bc});
                        }
                        if (inb(ar, ac) && board[ar][ac] == 0) {
                            bool dup = false;
                            for (auto &q : defs) if (q.r == ar && q.c == ac) { dup = true; break; }
                            if (!dup) defs.push_back({ar, ac});
                        }
                    }
                }
            }
        }
    }
    board[r][c] = 0;
    if (is_open3) {
        if (forced_defs) *forced_defs = defs;
        return 1;
    }
    return 0;
}

// Check if VCT wins for attacker p in <= max_ply plies (attacker moves first).
// Only allows forcing moves (4s and open-3s) for attacker; defender MUST answer all forced blocks
// (and can also counter-win if defender already has a 4/5!).
// Exactness note: if vct() returns TRUE with a valid defense list covering ALL blocks of the threat,
// AND defender has no counter-win/counter-4, it is a TRUE forced win!
bool vct(uint8_t p, int max_ply, vector<Move>* pv = nullptr) {
    if (++nodes_visited > node_limit) return false;
    uint8_t opp = 3 - p;
    auto wm = win_moves(p);
    if (!wm.empty()) { if (pv) pv->push_back(wm[0]); return true; }
    auto owm = win_moves(opp);
    if (owm.size() >= 2) return false; // opponent has double-4 win!
    if (max_ply <= 0) return false;

    // If opponent threatens immediate 5, attacker MUST block!
    if (owm.size() == 1) {
        Move b = owm[0];
        vector<Move> defs;
        int t = eval_threat(b.r, b.c, p, &defs);
        if (t == 0) return false; // block isn't forcing -> VCT fails
        if (t == 3) {
            // Double-4 or win
            if (pv) pv->push_back(b);
            return true;
        }
        board[b.r][b.c] = p;
        bool ok = true;
        if (t == 2) {
            // Single 4: opponent forced to play defs[0]
            Move dm = defs[0];
            board[dm.r][dm.c] = opp;
            ok = vct(p, max_ply - 2, pv);
            board[dm.r][dm.c] = 0;
        } else {
            // Open-3: opponent can play ANY cell in defs (or any counter-4!)
            // First check if opponent has a counter-4 elsewhere -> conservatively fail VCT
            // (so TRUE results stay 100% sound against counter-fours!)
            for (int r = 0; r < W && ok; ++r)
                for (int c = 0; c < L && ok; ++c)
                    if (board[r][c] == 0 && eval_threat(r, c, opp) >= 2)
                        ok = false;
            if (ok) {
                for (auto &dm : defs) {
                    board[dm.r][dm.c] = opp;
                    if (!vct(p, max_ply - 2, nullptr)) { ok = false; board[dm.r][dm.c] = 0; break; }
                    board[dm.r][dm.c] = 0;
                }
            }
        }
        board[b.r][b.c] = 0;
        if (ok && pv) pv->push_back(b);
        return ok;
    }

    // Collect forcing candidate moves within Chebyshev dist 3 of any stone
    struct Cand { int r, c, t; vector<Move> defs; };
    vector<Cand> cands;
    for (int r = 0; r < W; ++r) {
        for (int c = 0; c < L; ++c) {
            if (board[r][c] != 0) continue;
            bool near = false;
            for (int dr = -2; dr <= 2 && !near; ++dr)
                for (int dc = -2; dc <= 2 && !near; ++dc)
                    if (inb(r+dr, c+dc) && board[r+dr][c+dc] != 0) near = true;
            if (!near) continue;
            vector<Move> defs;
            int t = eval_threat(r, c, p, &defs);
            if (t >= 1) cands.push_back({r, c, t, std::move(defs)});
        }
    }
    sort(cands.begin(), cands.end(), [](const Cand& a, const Cand& b){
        if (a.t != b.t) return a.t > b.t;
        return a.defs.size() < b.defs.size();
    });

    for (auto &cd : cands) {
        if (cd.t == 3) { if (pv) pv->push_back({cd.r, cd.c}); return true; }
        board[cd.r][cd.c] = p;
        bool ok = true;
        if (cd.t == 2) {
            Move dm = cd.defs[0];
            board[dm.r][dm.c] = opp;
            // After blocking, if opp creates 5? No, handled in recursive call
            ok = vct(p, max_ply - 2, pv);
            board[dm.r][dm.c] = 0;
        } else {
            // Open-3: check opponent has NO counter-4 elsewhere (soundness!)
            for (int r = 0; r < W && ok; ++r)
                for (int c = 0; c < L && ok; ++c)
                    if (board[r][c] == 0 && eval_threat(r, c, opp) >= 2)
                        ok = false;
            if (ok) {
                for (auto &dm : cd.defs) {
                    board[dm.r][dm.c] = opp;
                    if (!vct(p, max_ply - 2, nullptr)) { ok = false; board[dm.r][dm.c] = 0; break; }
                    board[dm.r][dm.c] = 0;
                }
            }
        }
        board[cd.r][cd.c] = 0;
        if (ok) {
            if (pv) pv->push_back({cd.r, cd.c});
            return true;
        }
    }
    return false;
}

// Check if attacker (Black) can set up a VCT against a passive far-away White stone
// by placing 1, 2, 3, ... stones (i.e. test minimum quiet setup moves needed on S_w!)
void test_strip(int w, int l, int start_r) {
    W = w; L = l;
    memset(board, 0, sizeof(board));
    int sc = l / 2;
    board[start_r][sc] = 1; // 1.B at (start_r, sc)
    // Put a passive far stone? Just leave White stone off (infinite-far White stone!)
    // Try 1 quiet move -> 2nd Black stone, wait for White's BEST passive/active reply!
    cout << "=== S_" << w << " (sim " << w << "x" << l << ") first=" << start_r << "," << sc << " ===" << endl;
    // Check if Black with k FREE moves (0 White stones near) has a VCT!
    // (Necessary condition for Black beating a far-away White stone without counter-play!)
    for (int k = 1; k <= 3; ++k) {
        int found = 0;
        // Generate simple connected setups of k extra Black stones around (start_r, sc)
        vector<Move> pool;
        for (int r = max(0, start_r - 2); r <= min(W - 1, start_r + 2); ++r)
            for (int c = max(0, sc - 2); c <= min(L - 1, sc + 2); ++c)
                if (board[r][c] == 0) pool.push_back({r, c});
        if (k == 1) {
            for (auto &m : pool) {
                board[m.r][m.c] = 1;
                nodes_visited = 0; node_limit = 500000;
                vector<Move> pv;
                if (vct(1, 13, &pv)) {
                    found++;
                    if (found <= 3) {
                        cout << "  k=1 free setup (" << m.r << "," << m.c << ") -> VCT WIN! first="
                             << pv.back().r << "," << pv.back().c << " nodes=" << nodes_visited << endl;
                    }
                }
                board[m.r][m.c] = 0;
            }
            cout << "  k=1 free setups with VCT(<=13): " << found << "/" << pool.size() << endl;
        } else if (k == 2) {
            // Sample 1-step-ahead: try Black plays m1, then m2
            int tested = 0;
            for (size_t i = 0; i < pool.size() && found < 3; ++i) {
                board[pool[i].r][pool[i].c] = 1;
                for (size_t j = i + 1; j < pool.size() && found < 3; ++j) {
                    board[pool[j].r][pool[j].c] = 1;
                    tested++;
                    nodes_visited = 0; node_limit = 200000;
                    vector<Move> pv;
                    if (vct(1, 11, &pv)) {
                        found++;
                        cout << "  k=2 free setup (" << pool[i].r << "," << pool[i].c << ")+("
                             << pool[j].r << "," << pool[j].c << ") -> VCT WIN! first="
                             << pv.back().r << "," << pv.back().c << " nodes=" << nodes_visited << endl;
                    }
                    board[pool[j].r][pool[j].c] = 0;
                }
                board[pool[i].r][pool[i].c] = 0;
            }
            cout << "  k=2 free setups found=" << found << " (tested " << tested << ")" << endl;
        } else if (k == 3) {
            break;
        }
    }
}

int main() {
    for (int w = 5; w <= 8; ++w) {
        for (int r = 0; r <= (w - 1) / 2; ++r) {
            test_strip(w, 17, r);
        }
    }
    return 0;
}
