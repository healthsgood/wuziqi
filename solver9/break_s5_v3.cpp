// Clean structural local Draw rules test on S_5 (5x19) — 16-core adversarial OR-tree breaker!
// Every rule is simple, human-readable, and easy to formalize in Lean 4 if unbreakable.
// Every claimed win is independently replayed & verified directly on the board.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <random>
#include <thread>
#include <vector>
using namespace std;

enum Rule {
    BASE3_CTRL = 0,
    WT_25 = 1,
    WT_35 = 2,
    CROSS_ES = 3,
    CROSS_HYBRID = 4,
    ACTIVE_ES = 5,
    PAIR_H_OVERRIDE = 6
};

struct Win { int cells[5]; uint8_t dir; };

struct Env {
    int W, L, N;
    Rule rule;
    vector<Win> wins;
    vector<vector<int>> cw;

    void init(int w, int l, Rule r) {
        W=w; L=l; N=w*l; rule=r;
        wins.clear(); cw.assign(N,{});
        const int DR[4]={0,1,1,1}, DC[4]={1,0,1,-1};
        for(int rr=0;rr<W;rr++) for(int cc=0;cc<L;cc++) for(int d=0;d<4;d++){
            int r4=rr+DR[d]*4, c4=cc+DC[d]*4;
            if(r4<0||r4>=W||c4<0||c4>=L) continue;
            Win wi{{},(uint8_t)d}; int id=wins.size();
            for(int k=0;k<5;k++){ int ci=(rr+DR[d]*k)*L+(cc+DC[d]*k); wi.cells[k]=ci; cw[ci].push_back(id); }
            wins.push_back(wi);
        }
    }

    bool check_win(const uint8_t* bd, int ci, uint8_t p) const {
        for(int wid:cw[ci]){ bool ok=true; for(int k=0;k<5;k++) if(bd[wins[wid].cells[k]]!=p){ok=false;break;} if(ok) return true; }
        return false;
    }

    bool is_black_fork(const uint8_t* wb, const uint8_t* ww, int ci) const {
        int f_wins = 0, h_live2 = 0, vd_2 = 0;
        for(int w:cw[ci]) {
            if(ww[w]) continue;
            if(wb[w] == 3) f_wins++;
            else if(wb[w] == 2) {
                if(wins[w].dir == 0) h_live2++;
                else vd_2++;
            }
        }
        return (f_wins >= 2) || (f_wins >= 1 && h_live2 >= 1) || (f_wins >= 1 && vd_2 >= 1);
    }

    int def_move(const uint8_t* bd, const uint8_t* wb, const uint8_t* ww, int last_b) const {
        for(size_t i=0;i<wins.size();i++) if(ww[i]==4 && wb[i]==0)
            for(int k=0;k<5;k++) if(!bd[wins[i].cells[k]]) return wins[i].cells[k];
        for(size_t i=0;i<wins.size();i++) if(wb[i]==4 && ww[i]==0)
            for(int k=0;k<5;k++) if(!bd[wins[i].cells[k]]) return wins[i].cells[k];

        if(rule == CROSS_HYBRID) {
            int fk = -1, fsv = -1;
            for(int ci=0; ci<N; ci++) {
                if(bd[ci]) continue;
                if(is_black_fork(wb, ww, ci)) {
                    int sv = 0;
                    for(int w:cw[ci]) if(!ww[w]) sv += (wb[w]==0?1:wb[w]==1?3:wb[w]==2?9:27);
                    if(sv > fsv) { fsv = sv; fk = ci; }
                }
            }
            if(fk >= 0) return fk;
        }

        if(rule == PAIR_H_OVERRIDE) {
            int vd_m = -1, vd_sc = -1;
            for(int ci=0; ci<N; ci++) {
                if(bd[ci]) continue;
                int v3 = 0, sv = 0;
                for(int w:cw[ci]) if(!ww[w]) {
                    if(wins[w].dir != 0 && wb[w] >= 3) v3++;
                    sv += (wb[w]==0?1:wb[w]==1?3:wb[w]==2?9:27);
                }
                if(v3 > 0) {
                    int sc = v3 * 1000 + sv;
                    if(sc > vd_sc) { vd_sc = sc; vd_m = ci; }
                }
            }
            if(vd_m >= 0) return vd_m;
            int lr = last_b / L, lc = last_b % L;
            int pc = lc ^ 1;
            if(pc < L && !bd[lr * L + pc]) return lr * L + pc;
        }

        int best = -1, bm = -1;
        for(int ci=0; ci<N; ci++) {
            if(bd[ci]) continue;
            int sv = 0;
            if(rule == BASE3_CTRL || rule == PAIR_H_OVERRIDE) {
                for(int w:cw[ci]) if(!ww[w]) sv += (wb[w]==0?1:wb[w]==1?3:wb[w]==2?9:27);
            } else if(rule == WT_25) {
                for(int w:cw[ci]) if(!ww[w]) sv += (wb[w]==0?4:wb[w]==1?10:wb[w]==2?25:64);
            } else if(rule == WT_35) {
                for(int w:cw[ci]) if(!ww[w]) sv += (wb[w]==0?2:wb[w]==1?7:wb[w]==2?24:84);
            } else if(rule == CROSS_ES) {
                int c2 = 0;
                for(int w:cw[ci]) if(!ww[w]) {
                    int b = wb[w];
                    sv += (b==0?1:b==1?3:b==2?9:27);
                    if(b >= 2) c2++;
                }
                sv += 12 * c2 * c2;
            } else if(rule == CROSS_HYBRID) {
                int h1 = 0, vd1 = 0, c2 = 0;
                for(int w:cw[ci]) if(!ww[w]) {
                    int b = wb[w];
                    sv += (b==0?1:b==1?3:b==2?9:27);
                    if(b >= 2) c2++;
                    if(wins[w].dir == 0 && b >= 1) h1++;
                    if(wins[w].dir != 0 && b >= 1) vd1++;
                }
                if(h1 > 0 && vd1 > 0) sv += 15 * h1 * vd1;
                sv += 10 * c2 * c2;
            } else if(rule == ACTIVE_ES) {
                for(int w:cw[ci]) {
                    if(!ww[w]) { int b=wb[w]; sv += 10*(b==0?1:b==1?3:b==2?9:27); }
                    if(!wb[w]) { int a=ww[w]; sv += 7*(a==0?1:a==1?3:a==2?9:50); }
                }
            }
            if(sv > best) { best = sv; bm = ci; }
        }
        return bm;
    }

    int b_score(const uint8_t* wb, const uint8_t* ww, int ci) const {
        int s=0, b4=0, b3=0, o3=0;
        for(int w:cw[ci]){
            if(!wb[w] && ww[w]==4) o3++;
            if(ww[w]) continue;
            int b=wb[w];
            if(b==4) return 1000000;
            if(b==3){ b4++; s+=600; }
            else if(b==2){ b3++; s+=(wins[w].dir==0?85:55); }
            else if(b==1) s+=(wins[w].dir==0?12:8);
            else s+=1;
        }
        if(o3>0) s+=900000;
        if(b4>=2) s+=200000;
        if(b3>=2) s+=5000;
        return s;
    }

    int b_state(const uint8_t* wb, const uint8_t* ww) const {
        int s=0, k3=0;
        for(size_t i=0;i<wins.size();i++){ if(ww[i]) continue;
            if(wb[i]==4) s+=5000; else if(wb[i]==3){k3++; s+=260;} else if(wb[i]==2) s+=30; else if(wb[i]==1) s+=2; }
        if(k3>=2) s+=1500;
        return s;
    }

    bool verify(const vector<int>& seq) const {
        vector<uint8_t> bd(N,0), wb(wins.size(),0), ww(wins.size(),0);
        for(int m:seq){
            if(m<0||m>=N||bd[m]) return false;
            bd[m]=1; for(int w:cw[m]) wb[w]++;
            if(check_win(bd.data(),m,1)) return true;
            int wm = def_move(bd.data(), wb.data(), ww.data(), m);
            if(wm<0||bd[wm]) return false;
            bd[wm]=2; for(int w:cw[wm]) ww[w]++;
            if(check_win(bd.data(),wm,2)) return false;
        }
        return false;
    }
};

struct State { vector<uint8_t> bd, wb, ww; vector<int> hist; int score; };

bool attack(const Env& env, int r0, double secs, vector<int>& out, uint64_t& sims) {
    atomic<bool> found{false}; atomic<uint64_t> ts{0}; mutex mtx; vector<int> win;
    auto tend = chrono::steady_clock::now() + chrono::milliseconds((int)(secs*1000));
    auto rec = [&](const vector<int>& h){ lock_guard<mutex> lk(mtx); if(!found){ win=h; found=true; } };
    auto worker = [&](int tid){
        mt19937_64 rng(0xcafebabeULL ^ (tid*1013 + env.W*43 + env.rule*719 + r0*11));
        vector<uint8_t> bd(env.N), wb(env.wins.size()), ww(env.wins.size());
        vector<int> hist; vector<pair<int,int>> cs; uint64_t ls=0;
        if(tid < 10) {
            while(!found.load(memory_order_relaxed) && chrono::steady_clock::now()<tend){
                fill(bd.begin(),bd.end(),0); fill(wb.begin(),wb.end(),0); fill(ww.begin(),ww.end(),0); hist.clear();
                int bm=r0*env.L+env.L/2, temp=2+(tid%6);
                while(true){
                    bd[bm]=1; hist.push_back(bm); for(int w:env.cw[bm]) wb[w]++;
                    if(env.check_win(bd.data(),bm,1)){ rec(hist); break; }
                    int wm=env.def_move(bd.data(),wb.data(),ww.data(),bm);
                    if(wm<0||bd[wm]) break;
                    bd[wm]=2; for(int w:env.cw[wm]) ww[w]++;
                    if(env.check_win(bd.data(),wm,2)) break;
                    cs.clear(); int inst=-1;
                    for(int ci=0;ci<env.N;ci++){
                        if(bd[ci]) continue;
                        int sc=env.b_score(wb.data(),ww.data(),ci);
                        if(sc>=1000000){ inst=ci; break; }
                        if(sc>=12) cs.push_back({sc+(int)(rng()%(55*temp+1)), ci});
                    }
                    if(inst>=0) bm=inst;
                    else if(!cs.empty()){ sort(cs.begin(),cs.end(),[](auto&a,auto&b){return a.first>b.first;});
                        bm=cs[rng()%min((int)cs.size(),temp)].second; } else break;
                }
                ls++;
            }
        } else {
            const int BEAM=80;
            while(!found.load(memory_order_relaxed) && chrono::steady_clock::now()<tend){
                vector<State> beam; State s0;
                s0.bd.assign(env.N,0); s0.wb.assign(env.wins.size(),0); s0.ww.assign(env.wins.size(),0);
                int b0=r0*env.L+env.L/2; s0.bd[b0]=1; s0.hist.push_back(b0); for(int w:env.cw[b0]) s0.wb[w]++;
                int w0=env.def_move(s0.bd.data(),s0.wb.data(),s0.ww.data(),b0);
                s0.bd[w0]=2; for(int w:env.cw[w0]) s0.ww[w]++;
                s0.score=env.b_state(s0.wb.data(),s0.ww.data());
                beam.push_back(std::move(s0));
                for(int st=0;st<32 && !beam.empty() && !found.load(memory_order_relaxed);st++){
                    vector<State> nxt;
                    for(auto &cur:beam){
                        if(chrono::steady_clock::now()>=tend) break;
                        cs.clear();
                        for(int ci=0;ci<env.N;ci++){
                            if(cur.bd[ci]) continue;
                            int sc=env.b_score(cur.wb.data(),cur.ww.data(),ci);
                            if(sc>=1000000){ auto h2=cur.hist; h2.push_back(ci); rec(h2); break; }
                            if(sc>=16) cs.push_back({sc,ci});
                        }
                        if(found.load(memory_order_relaxed)) break;
                        int k=min((int)cs.size(),8);
                        partial_sort(cs.begin(),cs.begin()+k,cs.end(),[](auto&a,auto&b){return a.first>b.first;});
                        for(int i=0;i<k;i++){
                            State ns=cur; int bm=cs[i].second;
                            ns.bd[bm]=1; ns.hist.push_back(bm); for(int w:env.cw[bm]) ns.wb[w]++;
                            if(env.check_win(ns.bd.data(),bm,1)){ rec(ns.hist); break; }
                            int wm=env.def_move(ns.bd.data(),ns.wb.data(),ns.ww.data(),bm);
                            if(wm<0||ns.bd[wm]) continue;
                            ns.bd[wm]=2; for(int w:env.cw[wm]) ns.ww[w]++;
                            if(env.check_win(ns.bd.data(),wm,2)) continue;
                            ns.score=env.b_state(ns.wb.data(),ns.ww.data())+(int)(rng()%120);
                            nxt.push_back(std::move(ns)); ls++;
                        }
                        if(found.load(memory_order_relaxed)) break;
                    }
                    if(nxt.size()>BEAM){ partial_sort(nxt.begin(),nxt.begin()+BEAM,nxt.end(),[](auto&a,auto&b){return a.score>b.score;}); nxt.resize(BEAM); }
                    beam=std::move(nxt);
                }
            }
        }
        ts.fetch_add(ls);
    };
    vector<thread> thr; for(int i=0;i<16;i++) thr.emplace_back(worker,i);
    for(auto &t:thr) t.join();
    sims=ts.load();
    if(found.load()){ if(!env.verify(win)){ cerr<<"UNVERIFIED!\n"; exit(1);} out=win; return true; }
    return false;
}

const char* rn(Rule r){
    const char* n[]={"BASE3_CTRL  ","WT_2.5      ","WT_3.5      ","CROSS_ES    ","CROSS_HYBRID","ACTIVE_ES   ","PAIR_H_OVRD "};
    return n[r];
}

int main(){
    cout<<"=== ROUND 3: STRUCTURAL LOCAL RULES ON S_5 (5x19, 14s/rule, 16 cores) ==="<<endl;
    for(Rule r : {BASE3_CTRL, WT_25, WT_35, CROSS_ES, CROSS_HYBRID, ACTIVE_ES, PAIR_H_OVERRIDE}){
        Env e; e.init(5, 19, r); vector<int> seq; uint64_t sims=0;
        bool b = attack(e, 2, 14.0, seq, sims);
        cout<<"S_5 y=2 ["<<rn(r)<<"]: "
            <<(b?"BROKEN in "+to_string(seq.size())+" B-moves!":"*** HELD!! (0 wins) ***")
            <<"  sims="<<(sims/1000)<<"K"<<endl;
        if(!b) {
            for(int ry : {0, 1}) {
                uint64_t s2=0; vector<int> q2;
                bool b2 = attack(e, ry, 10.0, q2, s2);
                cout<<"  -> S_5 y="<<ry<<": "<<(b2?"BROKEN in "+to_string(q2.size()):"*** HELD!! ***")<<"  sims="<<(s2/1000)<<"K"<<endl;
            }
            Env e6; e6.init(6, 19, r); uint64_t s6=0; vector<int> q6;
            bool b6 = attack(e6, 3, 8.0, q6, s6);
            cout<<"  -> S_6 y=3: "<<(b6?"BROKEN in "+to_string(q6.size()):"*** HELD!! ***")<<"  sims="<<(s6/1000)<<"K"<<endl;
        }
    }
    return 0;
}
