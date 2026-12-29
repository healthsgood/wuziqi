// Test the ultra-clean reactive rule BLOCK_ALL_3 on S_5 (5x19) and S_6 (6x19):
// 1. Immediate 5 for White
// 2. Block any unblocked Black 4
// 3. Block any unblocked Black 3 (prefers cell hitting MOST unblocked Black windows!)
// 4. Else: maximize sum of weights (base 2/3/4) on unblocked windows (or block 2+2 forks!).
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

struct Win { int cells[5]; uint8_t dir; };
struct Env {
    int W, L, N, mode;
    vector<Win> wins;
    vector<vector<int>> cw;
    void init(int w, int l, int m) {
        W=w; L=l; N=w*l; mode=m;
        wins.clear(); cw.assign(N,{});
        const int DR[4]={0,1,1,1}, DC[4]={1,0,1,-1};
        for(int r=0;r<W;r++) for(int c=0;c<L;c++) for(int d=0;d<4;d++){
            int r4=r+DR[d]*4, c4=c+DC[d]*4;
            if(r4<0||r4>=W||c4<0||c4>=L) continue;
            Win wi{{},(uint8_t)d}; int id=wins.size();
            for(int k=0;k<5;k++){ int ci=(r+DR[d]*k)*L+(c+DC[d]*k); wi.cells[k]=ci; cw[ci].push_back(id); }
            wins.push_back(wi);
        }
    }
    bool check_win(const uint8_t* bd, int ci, uint8_t p) const {
        for(int wid:cw[ci]){ bool ok=true; for(int k=0;k<5;k++) if(bd[wins[wid].cells[k]]!=p){ok=false;break;} if(ok) return true; }
        return false;
    }
    int def_move(const uint8_t* bd, const uint8_t* wb, const uint8_t* ww) const {
        // 1. White immediate win
        for(size_t i=0;i<wins.size();i++) if(ww[i]==4 && wb[i]==0)
            for(int k=0;k<5;k++) if(!bd[wins[i].cells[k]]) return wins[i].cells[k];
        // 2. Block any Black 4
        for(size_t i=0;i<wins.size();i++) if(wb[i]==4 && ww[i]==0)
            for(int k=0;k<5;k++) if(!bd[wins[i].cells[k]]) return wins[i].cells[k];
        // 3. Block ANY Black 3 (picking cell killing the MOST unblocked 3-windows, then highest ES!)
        int b3_best=-1, b3_sc=-1;
        for(int ci=0;ci<N;ci++){
            if(bd[ci]) continue;
            int k3=0, sv=0;
            for(int wid:cw[ci]) if(ww[wid]==0){
                if(wb[wid]==3) k3++;
                sv += (wb[wid]==0?1:wb[wid]==1?3:wb[wid]==2?9:wb[wid]==3?81:10000);
            }
            if(k3>0){
                int sc = k3*10000 + sv;
                if(sc>b3_sc){ b3_sc=sc; b3_best=ci; }
            }
        }
        if(b3_best>=0) return b3_best;
        // 4. Mode 1: also block ANY cell creating a double-3 (two unblocked wb==2 windows)!
        if(mode == 1) {
            int f_best=-1, f_sc=-1;
            for(int ci=0;ci<N;ci++){
                if(bd[ci]) continue;
                int k2=0, sv=0;
                for(int wid:cw[ci]) if(ww[wid]==0){
                    if(wb[wid]>=2) k2++;
                    sv += (wb[wid]==0?1:wb[wid]==1?3:wb[wid]==2?12:100);
                }
                if(k2>=2){
                    int sc = k2*10000 + sv;
                    if(sc>f_sc){ f_sc=sc; f_best=ci; }
                }
            }
            if(f_best>=0) return f_best;
        }
        // 5. Fallback: highest weight on unblocked Black windows (ties -> closer to row 2)
        int best=-1, bm=-1;
        for(int ci=0;ci<N;ci++){
            if(bd[ci]) continue;
            int sv=0;
            for(int wid:cw[ci]) if(ww[wid]==0) sv += (wb[wid]==0?1:wb[wid]==1?3:wb[wid]==2?9:81);
            if(sv>best){ best=sv; bm=ci; }
        }
        return bm;
    }
    int b_score(const uint8_t* bd, const uint8_t* wb, const uint8_t* ww, int ci) const {
        int s=0, b4=0, b3=0, b2=0;
        for(int w:cw[ci]){ if(ww[w]) continue; int b=wb[w];
            if(b==4) return 1000000;
            if(b==3){ b4++; s+=700; }
            else if(b==2){ b3++; s+=120; }
            else if(b==1){ b2++; s+=18; }
            else s+=1;
        }
        if(b4>=2) s+=200000;
        if(b3>=2) s+=15000; // double-3 fork!
        if(b2>=3) s+=400;
        return s;
    }
    int b_state(const uint8_t* wb, const uint8_t* ww) const {
        int s=0, k3=0, k2=0;
        for(size_t i=0;i<wins.size();i++){ if(ww[i]) continue;
            if(wb[i]==4) s+=5000; else if(wb[i]==3){k3++; s+=300;} else if(wb[i]==2){k2++; s+=35;} else if(wb[i]==1) s+=3; }
        if(k3>=2) s+=2000;
        return s;
    }
    bool verify(const vector<int>& seq) const {
        vector<uint8_t> bd(N,0), wb(wins.size(),0), ww(wins.size(),0);
        for(int m:seq){
            if(m<0||m>=N||bd[m]) return false;
            bd[m]=1; for(int w:cw[m]) wb[w]++;
            if(check_win(bd.data(),m,1)) return true;
            int wm=def_move(bd.data(),wb.data(),ww.data());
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
        mt19937_64 rng(0xdeadbeef1234ULL ^ (tid*773 + env.W*31 + env.mode*101 + r0*7));
        vector<uint8_t> bd(env.N), wb(env.wins.size()), ww(env.wins.size());
        vector<int> hist; vector<pair<int,int>> cs; uint64_t ls=0;
        if(tid < 10) {
            while(!found.load(memory_order_relaxed) && chrono::steady_clock::now()<tend){
                fill(bd.begin(),bd.end(),0); fill(wb.begin(),wb.end(),0); fill(ww.begin(),ww.end(),0); hist.clear();
                int bm=r0*env.L+env.L/2, temp=2+(tid%6);
                while(true){
                    bd[bm]=1; hist.push_back(bm); for(int w:env.cw[bm]) wb[w]++;
                    if(env.check_win(bd.data(),bm,1)){ rec(hist); break; }
                    int wm=env.def_move(bd.data(),wb.data(),ww.data());
                    if(wm<0||bd[wm]) break;
                    bd[wm]=2; for(int w:env.cw[wm]) ww[w]++;
                    if(env.check_win(bd.data(),wm,2)) break;
                    cs.clear(); int inst=-1;
                    for(int ci=0;ci<env.N;ci++){
                        if(bd[ci]) continue;
                        int sc=env.b_score(bd.data(),wb.data(),ww.data(),ci);
                        if(sc>=1000000){ inst=ci; break; }
                        if(sc>=15) cs.push_back({sc+(int)(rng()%(60*temp+1)), ci});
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
                int w0=env.def_move(s0.bd.data(),s0.wb.data(),s0.ww.data());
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
                            int sc=env.b_score(cur.bd.data(),cur.wb.data(),cur.ww.data(),ci);
                            if(sc>=1000000){ auto h2=cur.hist; h2.push_back(ci); rec(h2); break; }
                            if(sc>=18) cs.push_back({sc,ci});
                        }
                        if(found.load(memory_order_relaxed)) break;
                        int k=min((int)cs.size(),8);
                        partial_sort(cs.begin(),cs.begin()+k,cs.end(),[](auto&a,auto&b){return a.first>b.first;});
                        for(int i=0;i<k;i++){
                            State ns=cur; int bm=cs[i].second;
                            ns.bd[bm]=1; ns.hist.push_back(bm); for(int w:env.cw[bm]) ns.wb[w]++;
                            if(env.check_win(ns.bd.data(),bm,1)){ rec(ns.hist); break; }
                            int wm=env.def_move(ns.bd.data(),ns.wb.data(),ns.ww.data());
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

int main(){
    cout<<"=== TESTING BLOCK_ALL_3 & BLK3+NOFORK (16 cores, verified) ==="<<endl;
    struct J{int w,l,r0,m; double s; const char* nm;};
    vector<J> jobs = {
        {5, 19, 2, 0, 12.0, "BLK3       "},
        {5, 19, 2, 1, 15.0, "BLK3+NOFORK"},
        {5, 19, 0, 1, 10.0, "BLK3+NOFORK"},
        {5, 19, 1, 1, 10.0, "BLK3+NOFORK"},
        {6, 19, 3, 0,  8.0, "BLK3       "},
        {6, 19, 3, 1, 10.0, "BLK3+NOFORK"},
        {7, 19, 3, 1,  8.0, "BLK3+NOFORK"},
    };
    for(auto &j:jobs){
        Env e; e.init(j.w,j.l,j.m); vector<int> seq; uint64_t sims=0;
        bool b = attack(e, j.r0, j.s, seq, sims);
        cout<<"S_"<<j.w<<" y="<<j.r0<<" ["<<j.nm<<"]: "
            <<(b?"BROKEN in "+to_string(seq.size())+" B-moves!":"*** HELD!! (0 wins) ***")
            <<"  sims="<<(sims/1000)<<"K"<<endl;
        if(b && seq.size()<=16){
            cout<<"  SEQ: "; for(int m:seq) cout<<"("<<m/j.l<<","<<m%j.l<<") "; cout<<endl;
        }
    }
    return 0;
}
