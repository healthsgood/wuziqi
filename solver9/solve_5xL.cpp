// Fast 64-bit solver for 5 x L (L <= 12, N <= 60 <= 64) Freestyle Gomoku!
// Tests: (1) static pairing at ply 0 (White defends after 1.B)
//        (2) 1-move pairing (stepPair) and 2-move pairing (shallow tree)
//        (3) exact window count vs max disjoint pairs!
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <vector>
using namespace std;

int W = 5, L = 6, N = 30;
struct Win { uint64_t mask; int cells[5]; };
vector<Win> wins;
vector<vector<int>> cell_wins;

void init_rect(int w, int l) {
    W = w; L = l; N = w * l;
    wins.clear();
    cell_wins.assign(N, {});
    const int DR[4] = {0, 1, 1, 1};
    const int DC[4] = {1, 0, 1, -1};
    for (int r = 0; r < W; ++r)
        for (int c = 0; c < L; ++c)
            for (int d = 0; d < 4; ++d) {
                int r4 = r + DR[d]*4, c4 = c + DC[d]*4;
                if (r4 < 0 || r4 >= W || c4 < 0 || c4 >= L) continue;
                Win wi{0, {}};
                int id = (int)wins.size();
                for (int k = 0; k < 5; ++k) {
                    int ci = (r + DR[d]*k) * L + (c + DC[d]*k);
                    wi.mask |= (1ULL << ci);
                    wi.cells[k] = ci;
                    cell_wins[ci].push_back(id);
                }
                wins.push_back(wi);
            }
}

uint64_t nodes_p = 0, limit_p = 500000;

bool find_pairing_rec(uint64_t used, uint64_t defn, uint64_t win_done_lo, uint64_t win_done_hi) {
    if (++nodes_p > limit_p) return false;
    int nw = (int)wins.size();
    // Pick unblocked, uncovered window with minimum available empty pairs (MRV)
    int best_wi = -1, best_cnt = 100;
    int avail_u[10], avail_v[10];
    for (int i = 0; i < nw; ++i) {
        if (i < 64) { if ((win_done_lo >> i) & 1ULL) continue; }
        else { if ((win_done_hi >> (i - 64)) & 1ULL) continue; }
        uint64_t m = wins[i].mask;
        if (m & defn) continue; // blocked by defender
        uint64_t emp = m & ~used;
        int e = __builtin_popcountll(emp);
        if (e < 2) return false; // cannot pair!
        int cnt = e * (e - 1) / 2;
        if (cnt < best_cnt) {
            best_cnt = cnt; best_wi = i;
            if (cnt == 1) break;
        }
    }
    if (best_wi == -1) return true;
    int ec[5], ne = 0;
    for (int k = 0; k < 5; ++k) {
        int c = wins[best_wi].cells[k];
        if (!((used >> c) & 1ULL)) ec[ne++] = c;
    }
    // Build pairs ordered by how many unblocked uncovered windows they hit
    struct Pr { int u, v, hits; };
    Pr prs[10]; int np = 0;
    for (int i = 0; i < ne; ++i)
        for (int j = i + 1; j < ne; ++j) {
            int u = ec[i], v = ec[j];
            int hits = 0;
            uint64_t pm = (1ULL << u) | (1ULL << v);
            for (int wi : cell_wins[u]) {
                if ((wins[wi].mask & pm) == pm && !(wins[wi].mask & defn)) {
                    bool done = (wi < 64) ? ((win_done_lo >> wi) & 1ULL) : ((win_done_hi >> (wi - 64)) & 1ULL);
                    if (!done) hits++;
                }
            }
            prs[np++] = {u, v, hits};
        }
    sort(prs, prs + np, [](const Pr& a, const Pr& b){ return a.hits > b.hits; });
    for (int i = 0; i < np; ++i) {
        uint64_t pm = (1ULL << prs[i].u) | (1ULL << prs[i].v);
        uint64_t nlo = win_done_lo, nhi = win_done_hi;
        for (int wi : cell_wins[prs[i].u]) {
            if ((wins[wi].mask & pm) == pm) {
                if (wi < 64) nlo |= (1ULL << wi);
                else nhi |= (1ULL << (wi - 64));
            }
        }
        if (find_pairing_rec(used | pm, defn, nlo, nhi)) return true;
    }
    return false;
}

bool has_pairing(uint64_t opp, uint64_t defn, uint64_t lim = 200000) {
    nodes_p = 0; limit_p = lim;
    return find_pairing_rec(opp | defn, defn, 0, 0);
}

// Compute minimum ES-like sum: unblocked windows count weighted by 2^(opp stones)
int es_sum(uint64_t opp, uint64_t defn) {
    int s = 0;
    for (auto &wi : wins) {
        if (wi.mask & defn) continue;
        s += 1 << __builtin_popcountll(wi.mask & opp);
    }
    return s;
}

// Can defender draw using 0-move static pairing, or 1-move pairing, or 2-move (shallow tree) pairing?
int test_white_def(int r0, int c0, int l) {
    uint64_t opp = 1ULL << (r0 * l + c0);
    if (has_pairing(opp, 0, 1000000)) return 0; // 0-move static pairing!
    // Try 1-move pairing (pick best defender move d covering most windows)
    vector<pair<int,int>> cands;
    for (int ci = 0; ci < N; ++ci) {
        if ((opp >> ci) & 1ULL) continue;
        int sc = 0;
        for (int wi : cell_wins[ci]) sc += 1 << __builtin_popcountll(wins[wi].mask & opp);
        cands.push_back({sc, ci});
    }
    sort(cands.rbegin(), cands.rend());
    for (auto &cd : cands) {
        if (has_pairing(opp, 1ULL << cd.second, 300000)) return 1;
    }
    // Try 2-move (step d1, then for every reply o2, stepPair d2) for top 4 d1 moves!
    for (int ti = 0; ti < min(4, (int)cands.size()); ++ti) {
        uint64_t d1 = 1ULL << cands[ti].second;
        bool all_ok = true;
        int solved = 0, total = 0;
        for (int o2 = 0; o2 < N; ++o2) {
            uint64_t ob = 1ULL << o2;
            if ((opp | d1) & ob) continue;
            total++;
            uint64_t opp2 = opp | ob;
            bool ok = has_pairing(opp2, d1, 50000);
            if (!ok) {
                // try 1 move d2
                vector<pair<int,int>> c2;
                for (int ci = 0; ci < N; ++ci) {
                    if ((opp2 | d1) & (1ULL << ci)) continue;
                    int sc = 0;
                    for (int wi : cell_wins[ci])
                        if (!(wins[wi].mask & d1))
                            sc += 1 << __builtin_popcountll(wins[wi].mask & opp2);
                    c2.push_back({sc, ci});
                }
                sort(c2.rbegin(), c2.rend());
                for (int j = 0; j < min(12, (int)c2.size()); ++j) {
                    if (has_pairing(opp2, d1 | (1ULL << c2[j].second), 50000)) {
                        ok = true; break;
                    }
                }
            }
            if (!ok) { all_ok = false; break; }
            solved++;
        }
        if (all_ok) return 2;
    }
    return -1; // needs depth >= 3!
}

// Compute max unblocked windows covered when defender plays best greedy move Sequence
// (measures how close reactive blocking gets to ES < 32!)
void check_rect(int w, int l) {
    init_rect(w, l);
    int h = 0, v = 0, d1 = 0, d2 = 0;
    for (int r = 0; r < w; ++r)
        for (int c = 0; c < l; ++c) {
            if (c + 4 < l) h++;
            if (r + 4 < w) v++;
            if (r + 4 < w && c + 4 < l) d1++;
            if (r + 4 < w && c - 4 >= 0) d2++;
        }
    cout << "=== " << w << "x" << l << " (N=" << N << ", wins=" << wins.size()
         << " [H=" << h << " V=" << v << " D1=" << d1 << " D2=" << d2 << "], max_pairs=" << ((N-1)/2) << ") ===" << endl;
    for (int r = 0; r <= (w - 1) / 2; ++r) {
        int c = l / 2;
        int res = test_white_def(r, c, l);
        int es0 = es_sum(1ULL << (r * l + c), 0);
        cout << "  1.B(" << r << "," << c << "): ES=" << es0
             << "  white_def_depth=" << (res >= 0 ? to_string(res) : ">=3 (or timeout)")
             << (res == 0 ? " [STATIC PAIRING!]" : res == 1 ? " [1-MOVE PAIRING!]" : res == 2 ? " [2-MOVE PAIRING!]" : "")
             << endl;
    }
}

int main() {
    for (int l : {5, 6, 7, 8, 9, 10}) {
        check_rect(5, l);
    }
    return 0;
}
