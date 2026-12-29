// 16-core 1-player adversarial BREAKER against deterministic local Draw rules D
// on strips S_5 (5x19) and S_6 (6x19).
// Because D is deterministic, breaking D is a pure OR-tree puzzle!
// Every claimed win is independently replayed & verified directly on the board.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <mutex>
#include <random>
#include <thread>
#include <vector>
using namespace std;

enum DefRule { PURE_ES = 0, BASE3_ES = 1, LOCAL_ES = 2, H_BOOST_ES = 3 };

struct Win { int cells[5]; uint8_t dir; };

struct StripEnv {
    int W, L, N;
    vector<Win> wins;
    vector<vector<int>> cw;
    DefRule rule;
    int wt[5];

    void init(int w, int l, DefRule r) {
        W = w; L = l; N = w * l; rule = r;
        if (r == BASE3_ES) { wt[0]=1; wt[1]=3; wt[2]=9; wt[3]=27; wt[4]=100000; }
        else { wt[0]=1; wt[1]=2; wt[2]=4; wt[3]=8; wt[4]=100000; }
        wins.clear(); cw.assign(N, {});
        const int DR[4]={0,1,1,1}, DC[4]={1,0,1,-1};
        for (int rr=0; rr<W; rr++)
            for (int cc=0; cc<L; cc++)
                for (int d=0; d<4; d++) {
                    int r4=rr+DR[d]*4, c4=cc+DC[d]*4;
                    if (r4<0||r4>=W||c4<0||c4>=L) continue;
                    Win wi{{},(uint8_t)d};
                    int id=(int)wins.size();
                    for (int k=0; k<5; k++) {
                        int ci=(rr+DR[d]*k)*L+(cc+DC[d]*k);
                        wi.cells[k]=ci;
                        cw[ci].push_back(id);
                    }
                    wins.push_back(wi);
                }
    }

    bool check_win(const uint8_t* bd, int ci, uint8_t p) const {
        for (int wid : cw[ci]) {
            bool ok = true;
            for (int k=0; k<5; k++) if (bd[wins[wid].cells[k]] != p) { ok = false; break; }
            if (ok) return true;
        }
        return false;
    }

    int defender_move(const uint8_t* bd, const uint8_t* wb, const uint8_t* ww, int last_b) const {
        for (size_t i=0; i<wins.size(); i++)
            if (ww[i] == 4 && wb[i] == 0)
                for (int k=0; k<5; k++) if (!bd[wins[i].cells[k]]) return wins[i].cells[k];
        for (size_t i=0; i<wins.size(); i++)
            if (wb[i] == 4 && ww[i] == 0)
                for (int k=0; k<5; k++) if (!bd[wins[i].cells[k]]) return wins[i].cells[k];

        int lc = last_b % L;
        int best = -1, bm = -1;
        for (int ci=0; ci<N; ci++) {
            if (bd[ci]) continue;
            if (rule == LOCAL_ES) {
                int c = ci % L;
                if (abs(c - lc) > 4) continue;
            }
            int sv = 0;
            for (int wid : cw[ci]) {
                if (ww[wid] == 0) {
                    int b = wb[wid];
                    int v = wt[b];
                    if (rule == H_BOOST_ES && wins[wid].dir == 0 && b >= 2) v *= 3;
                    sv += v;
                }
            }
            if (sv > best) { best = sv; bm = ci; }
        }
        if (bm < 0) {
            for (int ci=0; ci<N; ci++) if (!bd[ci]) return ci;
        }
        return bm;
    }

    int black_threat_score(const uint8_t* bd, const uint8_t* wb, const uint8_t* ww) const {
        int sc = 0, b3 = 0, b4 = 0, hopen3 = 0;
        for (size_t i=0; i<wins.size(); i++) {
            if (ww[i]) continue;
            int b = wb[i];
            if (b == 4) b4++;
            else if (b == 3) {
                b3++; sc += 180;
                if (wins[i].dir == 0) {
                    int c0 = wins[i].cells[0], c4 = wins[i].cells[4];
                    int r = c0 / L, col0 = c0 % L, col4 = c4 % L;
                    if (!bd[c0] && !bd[c4] && col0 > 0 && !bd[r*L+col0-1] && col4+1 < L && !bd[r*L+col4+1])
                        hopen3++;
                }
            }
            else if (b == 2) sc += 22;
            else if (b == 1) sc += 2;
        }
        if (b4 >= 2) sc += 100000;
        if (hopen3 >= 2) sc += 4000;
        if (hopen3 >= 1 && b3 >= 2) sc += 1200;
        sc += b3 * 40;
        return sc;
    }

    int black_move_score(const uint8_t* bd, const uint8_t* wb, const uint8_t* ww, int ci) const {
        int s = 0, b4 = 0, b3 = 0;
        for (int wid : cw[ci]) {
            if (ww[wid]) continue;
            int b = wb[wid];
            if (b == 4) return 1000000;
            if (b == 3) { b4++; s += 500; }
            else if (b == 2) { b3++; s += (wins[wid].dir == 0 ? 75 : 50); }
            else if (b == 1) s += (wins[wid].dir == 0 ? 12 : 8);
            else s += 1;
        }
        if (b4 >= 2) s += 100000;
        if (b3 >= 2) s += 200;
        return s;
    }

    bool verify_black_win(const vector<int>& bmoves) const {
        vector<uint8_t> bd(N, 0), wb(wins.size(), 0), ww(wins.size(), 0);
        for (size_t t=0; t<bmoves.size(); t++) {
            int bm = bmoves[t];
            if (bm < 0 || bm >= N || bd[bm]) return false;
            bd[bm] = 1;
            for (int wid : cw[bm]) wb[wid]++;
            if (check_win(bd.data(), bm, 1)) return true;
            int wm = defender_move(bd.data(), wb.data(), ww.data(), bm);
            if (wm < 0 || bd[wm]) return false;
            bd[wm] = 2;
            for (int wid : cw[wm]) ww[wid]++;
            if (check_win(bd.data(), wm, 2)) return false;
        }
        return false;
    }
};

struct State {
    vector<uint8_t> bd, wb, ww;
    vector<int> hist;
    int score;
};

bool break_rule(const StripEnv& env, int r0, double secs, vector<int>& out_seq, uint64_t& out_sims) {
    atomic<bool> found{false};
    atomic<uint64_t> total_sims{0};
    mutex mtx;
    vector<int> win_seq;
    auto t_end = chrono::steady_clock::now() + chrono::milliseconds((int)(secs * 1000));
    int nthreads = 16;

    auto record_win = [&](const vector<int>& h) {
        lock_guard<mutex> lk(mtx);
        if (!found.load()) { win_seq = h; found.store(true); }
    };

    auto worker = [&](int tid) {
        mt19937_64 rng(0x9e3779b97f4a7c15ULL ^ (tid * 1337 + r0 * 97 + env.W * 17 + env.rule * 1009));
        vector<uint8_t> bd(env.N), wb(env.wins.size()), ww(env.wins.size());
        vector<int> hist;
        vector<pair<int,int>> cands;
        uint64_t local_sims = 0;

        if (tid < 10) {
            while (!found.load(memory_order_relaxed) && chrono::steady_clock::now() < t_end) {
                fill(bd.begin(), bd.end(), 0);
                fill(wb.begin(), wb.end(), 0);
                fill(ww.begin(), ww.end(), 0);
                hist.clear();
                int bm = r0 * env.L + env.L / 2;
                int temp = 2 + (tid % 5);
                while (true) {
                    bd[bm] = 1; hist.push_back(bm);
                    for (int wid : env.cw[bm]) wb[wid]++;
                    if (env.check_win(bd.data(), bm, 1)) { record_win(hist); break; }
                    int wm = env.defender_move(bd.data(), wb.data(), ww.data(), bm);
                    if (wm < 0 || bd[wm]) break;
                    bd[wm] = 2;
                    for (int wid : env.cw[wm]) ww[wid]++;
                    if (env.check_win(bd.data(), wm, 2)) break;

                    cands.clear();
                    int inst = -1;
                    for (int ci=0; ci<env.N; ci++) {
                        if (bd[ci]) continue;
                        int sc = env.black_move_score(bd.data(), wb.data(), ww.data(), ci);
                        if (sc >= 1000000) { inst = ci; break; }
                        if (sc >= 10) {
                            int noise = (int)(rng() % (40 * temp + 1));
                            cands.push_back({sc + noise, ci});
                        }
                    }
                    if (inst >= 0) bm = inst;
                    else if (!cands.empty()) {
                        sort(cands.begin(), cands.end(), [](auto&a,auto&b){return a.first>b.first;});
                        int lim = min((int)cands.size(), temp);
                        bm = cands[rng() % lim].second;
                    } else {
                        break;
                    }
                }
                local_sims++;
            }
        } else {
            const int BEAM = 80;
            while (!found.load(memory_order_relaxed) && chrono::steady_clock::now() < t_end) {
                vector<State> beam;
                State s0;
                s0.bd.assign(env.N, 0); s0.wb.assign(env.wins.size(), 0); s0.ww.assign(env.wins.size(), 0);
                int b0 = r0 * env.L + env.L / 2;
                s0.bd[b0] = 1; s0.hist.push_back(b0);
                for (int wid : env.cw[b0]) s0.wb[wid]++;
                int w0 = env.defender_move(s0.bd.data(), s0.wb.data(), s0.ww.data(), b0);
                s0.bd[w0] = 2; for (int wid : env.cw[w0]) s0.ww[wid]++;
                s0.score = env.black_threat_score(s0.bd.data(), s0.wb.data(), s0.ww.data());
                beam.push_back(std::move(s0));

                for (int step = 0; step < 30 && !beam.empty() && !found.load(memory_order_relaxed); step++) {
                    vector<State> next;
                    for (auto &st : beam) {
                        if (chrono::steady_clock::now() >= t_end) break;
                        cands.clear();
                        for (int ci=0; ci<env.N; ci++) {
                            if (st.bd[ci]) continue;
                            int sc = env.black_move_score(st.bd.data(), st.wb.data(), st.ww.data(), ci);
                            if (sc >= 1000000) {
                                auto h2 = st.hist; h2.push_back(ci);
                                record_win(h2);
                                break;
                            }
                            if (sc >= 16) cands.push_back({sc, ci});
                        }
                        if (found.load(memory_order_relaxed)) break;
                        int k = min((int)cands.size(), 8);
                        partial_sort(cands.begin(), cands.begin()+k, cands.end(), [](auto&a,auto&b){return a.first>b.first;});
                        for (int i=0; i<k; i++) {
                            int bm = cands[i].second;
                            State ns = st;
                            ns.bd[bm] = 1; ns.hist.push_back(bm);
                            for (int wid : env.cw[bm]) ns.wb[wid]++;
                            if (env.check_win(ns.bd.data(), bm, 1)) { record_win(ns.hist); break; }
                            int wm = env.defender_move(ns.bd.data(), ns.wb.data(), ns.ww.data(), bm);
                            if (wm < 0 || ns.bd[wm]) continue;
                            ns.bd[wm] = 2; for (int wid : env.cw[wm]) ns.ww[wid]++;
                            if (env.check_win(ns.bd.data(), wm, 2)) continue;
                            ns.score = env.black_threat_score(ns.bd.data(), ns.wb.data(), ns.ww.data()) + (int)(rng() % 120);
                            next.push_back(std::move(ns));
                            local_sims++;
                        }
                        if (found.load(memory_order_relaxed)) break;
                    }
                    if (next.size() > BEAM) {
                        partial_sort(next.begin(), next.begin()+BEAM, next.end(), [](const State& a, const State& b){return a.score>b.score;});
                        next.resize(BEAM);
                    }
                    beam = std::move(next);
                }
            }
        }
        total_sims.fetch_add(local_sims, memory_order_relaxed);
    };

    vector<thread> ts;
    for (int i=0; i<nthreads; i++) ts.emplace_back(worker, i);
    for (auto &t : ts) t.join();
    out_sims = total_sims.load();
    if (found.load()) {
        if (!env.verify_black_win(win_seq)) {
            cerr << "INTERNAL ERROR: unverified win_seq!\n";
            exit(1);
        }
        out_seq = win_seq;
        return true;
    }
    return false;
}

const char* rule_name(DefRule r) {
    switch (r) {
        case PURE_ES: return "PURE_ES ";
        case BASE3_ES: return "BASE3_ES";
        case LOCAL_ES: return "LOCAL_ES";
        case H_BOOST_ES: return "H_BOOST ";
    }
    return "?";
}

int main() {
    cout << "=== 16-CORE ADVERSARIAL BREAKER (OR-TREE, INDEPENDENTLY VERIFIED) ===" << endl;
    struct Job { int w, l, r0; DefRule rule; double secs; };
    vector<Job> jobs = {
        {5, 19, 2, PURE_ES,    8.0},
        {5, 19, 0, PURE_ES,    6.0},
        {5, 19, 1, PURE_ES,    6.0},
        {5, 19, 2, BASE3_ES,   8.0},
        {5, 19, 2, LOCAL_ES,   8.0},
        {5, 19, 2, H_BOOST_ES, 6.0},
        {6, 19, 3, PURE_ES,    6.0},
        {6, 19, 3, BASE3_ES,   6.0},
        {6, 19, 3, LOCAL_ES,   6.0},
    };
    for (auto &j : jobs) {
        StripEnv env; env.init(j.w, j.l, j.rule);
        vector<int> seq; uint64_t sims = 0;
        bool broke = break_rule(env, j.r0, j.secs, seq, sims);
        cout << "S_" << j.w << "(" << j.w << "x" << j.l << ") y=" << j.r0
             << " [" << rule_name(j.rule) << "]: "
             << (broke ? "BROKEN!! VERIFIED WIN in " + to_string(seq.size()) + " B-moves!" : "HELD! (0 wins)")
             << "  sims=" << (sims/1000) << "K" << endl;
        if (broke) {
            cout << "  B-SEQ: ";
            for (int m : seq) cout << "(" << m/j.l << "," << m%j.l << ") ";
            cout << endl;
        }
    }
    return 0;
}
