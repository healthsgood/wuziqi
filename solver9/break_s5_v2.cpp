// Test progressively stronger deterministic local Draw rules on S_5 (5x19) and S_6 (6x19)
// using 16-core adversarial OR-tree breaker!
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

enum DefRule { BASE3=0, BASE4=1, BASE5=2, BLOCK_H3_BASE4=3, ANTI_DOUBLE_BASE4=4, BASE10=5, LOOKAHEAD_1PLY=6 };
struct Win { int cells[5]; uint8_t dir; };

struct Env {
    int W, L, N;
    vector<Win> wins;
    vector<vector<int>> cw;
    DefRule rule;
    int wt[5];

    void init(int w, int l, DefRule r) {
        W=w; L=l; N=w*l; rule=r;
        int b = (r==BASE3)?3 : (r==BASE4||r==BLOCK_H3_BASE4||r==ANTI_DOUBLE_BASE4||r==LOOKAHEAD_1PLY)?4 : (r==BASE5)?5 : 10;
        wt[0]=1; wt[1]=b; wt[2]=b*b; wt[3]=b*b*b; wt[4]=100000;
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

    int count_fours_created(const uint8_t* bd, const uint8_t* wb, const uint8_t* ww, int ci) const {
        int nf = 0;
        for(int wid:cw[ci]) if(ww[wid]==0 && wb[wid]==3) nf++;
        return nf;
    }

    // Does placing Black at `ci` create an open-4 (2 distinct winning empty squares)?
    bool makes_open4(uint8_t* bd, uint8_t* wb, const uint8_t* ww, int ci) const {
        bd[ci]=1; for(int w:cw[ci]) wb[w]++;
        int ws[4], nw=0;
        for(int w:cw[ci]) if(ww[w]==0 && wb[w]==4) {
            for(int k=0;k<5;k++){ int c=wins[w].cells[k]; if(!bd[c]){
                bool dup=false; for(int j=0;j<nw;j++) if(ws[j]==c) dup=true;
                if(!dup && nw<4) ws[nw++]=c;
            }}
        }
        for(int w:cw[ci]) wb[w]--; bd[ci]=0;
        return nw >= 2;
    }

    int defender_move(uint8_t* bd, uint8_t* wb, const uint8_t* ww) const {
        // 1. White immediate win
        for(size_t i=0;i<wins.size();i++) if(ww[i]==4 && wb[i]==0)
            for(int k=0;k<5;k++) if(!bd[wins[i].cells[k]]) return wins[i].cells[k];
        // 2. Black immediate 4 block
        for(size_t i=0;i<wins.size();i++) if(wb[i]==4 && ww[i]==0)
            for(int k=0;k<5;k++) if(!bd[wins[i].cells[k]]) return wins[i].cells[k];

        // 3. Rule-specific tactical overrides
        if(rule == BLOCK_H3_BASE4 || rule == ANTI_DOUBLE_BASE4 || rule == LOOKAHEAD_1PLY) {
            // Check if Black has a cell creating an open-4 (i.e. a live-3 exists!)
            int best_t = -1, best_sv = -1;
            for(int ci=0; ci<N; ci++) {
                if(bd[ci]) continue;
                if(makes_open4(bd, wb, ww, ci)) {
                    int sv = 0;
                    for(int w:cw[ci]) if(ww[w]==0) sv += wt[wb[w]];
                    if(sv > best_sv) { best_sv = sv; best_t = ci; }
                }
            }
            if(best_t >= 0 && rule == BLOCK_H3_BASE4) return best_t;
            if(best_t >= 0) {
                // In ANTI_DOUBLE / LOOKAHEAD, prefer a block that kills open4 AND doesn't leave another open4!
                int alt = -1, alt_sv = -1;
                for(int ci=0; ci<N; ci++) {
                    if(bd[ci]) continue;
                    // Check if ci touches any open4-creator
                    bd[ci]=2;
                    bool ok=true;
                    for(int e=0; e<N && ok; e++){
                        if(bd[e]) continue;
                        if(makes_open4(bd, wb, ww, e)) ok=false; // note: ww isn't updated for ci, check directly!
                    }
                    bd[ci]=0;
                }
                return best_t;
            }
        }

        if(rule == LOOKAHEAD_1PLY) {
            // 1-ply: minimize max_b (next Black threat potential) with ES tie-break!
            int best_m = -1;
            long long best_val = (1LL<<60);
            for(int ci=0; ci<N; ci++) {
                if(bd[ci]) continue;
                // Only consider cells near Black stones
                bool near=false;
                for(int w:cw[ci]) if(ww[w]==0 && wb[w]>0){ near=true; break; }
                if(!near) continue;
                // Evaluate state after White plays ci
                long long pot = 0;
                int max_f = 0;
                for(int w:cw[ci]) if(ww[w]==0) pot -= wt[wb[w]] * 10LL;
                // Penalize any remaining cell where Black creates >=2 fours or open-4!
                for(int e=0; e<N; e++) {
                    if(bd[e] || e==ci) continue;
                    int f=0; bool hit_ci=false;
                    for(int w:cw[e]) {
                        if(ww[w]) continue;
                        // skip if ci is inside w
                        bool inw=false; for(int k=0;k<5;k++) if(wins[w].cells[k]==ci){inw=true;break;}
                        if(inw) continue;
                        if(wb[w]==3) f++;
                    }
                    if(f >= 2) { pot += 500000; max_f = max(max_f, f); }
                }
                if(pot < best_val) { best_val = pot; best_m = ci; }
            }
            if(best_m >= 0) return best_m;
        }

        if(rule == ANTI_DOUBLE_BASE4) {
            // If there's an empty cell where Black makes >=2 threes (fork), strongly prioritize blocking it!
            int fork_m = -1, fork_sc = 0;
            for(int ci=0; ci<N; ci++) {
                if(bd[ci]) continue;
                int c2=0;
                for(int w:cw[ci]) if(ww[w]==0 && wb[w]>=2) c2++;
                if(c2 >= 2) {
                    int sv=0; for(int w:cw[ci]) if(ww[w]==0) sv+=wt[wb[w]];
                    if(sv > fork_sc) { fork_sc = sv; fork_m = ci; }
                }
            }
            if(fork_m >= 0 && fork_sc >= 24) return fork_m;
        }

        // Standard ES greedy
        int best=-1, bm=-1;
        for(int ci=0; ci<N; ci++) {
            if(bd[ci]) continue;
            int sv=0;
            for(int w:cw[ci]) if(ww[w]==0) sv+=wt[wb[w]];
            if(sv>best){ best=sv; bm=ci; }
        }
        return bm;
    }

    int black_move_score(const uint8_t* bd, const uint8_t* wb, const uint8_t* ww, int ci) const {
        int s=0, b4=0, b3=0;
        for(int w:cw[ci]){
            if(ww[w]) continue;
            int b=wb[w];
            if(b==4) return 1000000;
            if(b==3){ b4++; s+=600; }
            else if(b==2){ b3++; s+=(wins[w].dir==0?80:55); }
            else if(b==1) s+=(wins[w].dir==0?12:8);
            else s+=1;
        }
        if(b4>=2) s+=100000;
        if(b3>=2) s+=250;
        return s;
    }

    int black_threat_score(const uint8_t* bd, const uint8_t* wb, const uint8_t* ww) const {
        int sc=0, b3=0, b4=0;
        for(size_t i=0;i<wins.size();i++){
            if(ww[i]) continue;
            int b=wb[i];
            if(b==4) b4++; else if(b==3){ b3++; sc+=220; } else if(b==2) sc+=25; else if(b==1) sc+=2;
        }
        if(b4>=2) sc+=100000;
        sc += b3*50;
        return sc;
    }

    bool verify(const vector<int>& bm) const {
        vector<uint8_t> bd(N,0), wb(wins.size(),0), ww(wins.size(),0);
        for(int m:bm){
            if(m<0||m>=N||bd[m]) return false;
            bd[m]=1; for(int w:cw[m]) wb[w]++;
            if(check_win(bd.data(),m,1)) return true;
            int wm = defender_move(bd.data(), wb.data(), ww.data());
            if(wm<0||bd[wm]) return false;
            bd[wm]=2; for(int w:cw[wm]) ww[w]++;
            if(check_win(bd.data(),wm,2)) return false;
        }
        return false;
    }
};

struct State { vector<uint8_t> bd, wb, ww; vector<int> hist; int score; };

bool run_break(const Env& env, int r0, double secs, vector<int>& out, uint64_t& sims) {
    atomic<bool> found{false}; atomic<uint64_t> ts{0}; mutex mtx; vector<int> win;
    auto tend = chrono::steady_clock::now() + chrono::milliseconds((int)(secs*1000));
    auto rec = [&](const vector<int>& h){ lock_guard<mutex> lk(mtx); if(!found){ win=h; found=true; } };
    auto worker = [&](int tid){
        mt19937_64 rng(0x1337beefULL ^ (tid*997 + r0*37 + env.W*13 + env.rule*401));
        vector<uint8_t> bd(env.N), wb(env.wins.size()), ww(env.wins.size());
        vector<int> hist; vector<pair<int,int>> cands; uint64_t ls=0;
        if(tid < 12) {
            while(!found.load(memory_order_relaxed) && chrono::steady_clock::now() < tend) {
                fill(bd.begin(),bd.end(),0); fill(wb.begin(),wb.end(),0); fill(ww.begin(),ww.end(),0); hist.clear();
                int bm = r0*env.L + env.L/2, temp = 2 + (tid%6);
                while(true){
                    bd[bm]=1; hist.push_back(bm); for(int w:env.cw[bm]) wb[w]++;
                    if(env.check_win(bd.data(),bm,1)){ rec(hist); break; }
                    int wm = env.defender_move(bd.data(), wb.data(), ww.data());
                    if(wm<0||bd[wm]) break;
                    bd[wm]=2; for(int w:env.cw[wm]) ww[w]++;
                    if(env.check_win(bd.data(),wm,2)) break;
                    cands.clear(); int inst=-1;
                    for(int ci=0;ci<env.N;ci++){
                        if(bd[ci]) continue;
                        int sc=env.black_move_score(bd.data(),wb.data(),ww.data(),ci);
                        if(sc>=1000000){ inst=ci; break; }
                        if(sc>=10) cands.push_back({sc+(int)(rng()%(45*temp+1)), ci});
                    }
                    if(inst>=0) bm=inst;
                    else if(!cands.empty()){
                        sort(cands.begin(),cands.end(),[](auto&a,auto&b){return a.first>b.first;});
                        bm = cands[rng()%min((int)cands.size(),temp)].second;
                    } else break;
                }
                ls++;
            }
        } else {
            const int BEAM=60;
            while(!found.load(memory_order_relaxed) && chrono::steady_clock::now() < tend) {
                vector<State> beam; State s0;
                s0.bd.assign(env.N,0); s0.wb.assign(env.wins.size(),0); s0.ww.assign(env.wins.size(),0);
                int b0=r0*env.L+env.L/2; s0.bd[b0]=1; s0.hist.push_back(b0); for(int w:env.cw[b0]) s0.wb[w]++;
                int w0=env.defender_move(s0.bd.data(),s0.wb.data(),s0.ww.data());
                s0.bd[w0]=2; for(int w:env.cw[w0]) s0.ww[w]++;
                s0.score=env.black_threat_score(s0.bd.data(),s0.wb.data(),s0.ww.data());
                beam.push_back(std::move(s0));
                for(int st=0;st<28 && !beam.empty() && !found.load(memory_order_relaxed);st++){
                    vector<State> nxt;
                    for(auto &cur:beam){
                        if(chrono::steady_clock::now()>=tend) break;
                        cands.clear();
                        for(int ci=0;ci<env.N;ci++){
                            if(cur.bd[ci]) continue;
                            int sc=env.black_move_score(cur.bd.data(),cur.wb.data(),cur.ww.data(),ci);
                            if(sc>=1000000){ auto h2=cur.hist; h2.push_back(ci); rec(h2); break; }
                            if(sc>=16) cands.push_back({sc,ci});
                        }
                        if(found.load(memory_order_relaxed)) break;
                        int k=min((int)cands.size(),7);
                        partial_sort(cands.begin(),cands.begin()+k,cands.end(),[](auto&a,auto&b){return a.first>b.first;});
                        for(int i=0;i<k;i++){
                            State ns=cur; int bm=cands[i].second;
                            ns.bd[bm]=1; ns.hist.push_back(bm); for(int w:env.cw[bm]) ns.wb[w]++;
                            if(env.check_win(ns.bd.data(),bm,1)){ rec(ns.hist); break; }
                            int wm=env.defender_move(ns.bd.data(),ns.wb.data(),ns.ww.data());
                            if(wm<0||ns.bd[wm]) continue;
                            ns.bd[wm]=2; for(int w:env.cw[wm]) ns.ww[w]++;
                            if(env.check_win(ns.bd.data(),wm,2)) continue;
                            ns.score=env.black_threat_score(ns.bd.data(),ns.wb.data(),ns.ww.data())+(int)(rng()%150);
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

const char* rn(DefRule r){
    const char* n[]={"BASE3   ","BASE4   ","BASE5   ","BLK_H3_4","ANTI_DBL","BASE10  ","1PLY_ES "};
    return n[r];
}

int main(){
    cout<<"=== TESTING STRONGER LOCAL DRAW RULES ON S_5 (5x19, 10s/rule, 16 cores) ==="<<endl;
    for(DefRule r : {BASE4, BASE5, BASE10, BLOCK_H3_BASE4, ANTI_DOUBLE_BASE4, LOOKAHEAD_1PLY}){
        Env env; env.init(5, 19, r);
        vector<int> seq; uint64_t sims=0;
        bool b = run_break(env, 2, 10.0, seq, sims);
        cout<<"S_5 y=2 ["<<rn(r)<<"]: "<<(b?"BROKEN in "+to_string(seq.size())+" B-moves!":"HELD! (0 wins)")<<"  sims="<<(sims/1000)<<"K"<<endl;
    }
    cout<<"=== SAME RULES ON S_6 (6x19, 6s/rule) ==="<<endl;
    for(DefRule r : {BASE5, BASE10, BLOCK_H3_BASE4, LOOKAHEAD_1PLY}){
        Env env; env.init(6, 19, r);
        vector<int> seq; uint64_t sims=0;
        bool b = run_break(env, 3, 6.0, seq, sims);
        cout<<"S_6 y=3 ["<<rn(r)<<"]: "<<(b?"BROKEN in "+to_string(seq.size())+" B-moves!":"HELD! (0 wins)")<<"  sims="<<(sims/1000)<<"K"<<endl;
    }
    return 0;
}
