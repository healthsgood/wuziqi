#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <random>
#include <vector>
using namespace std;

int W, L, N;
uint8_t bd[256];
uint64_t ZOB[2][256], cur_hash = 0;
uint64_t nodes = 0;
bool stop_flag = false;
chrono::steady_clock::time_point deadline;
struct TT { uint64_t key; int16_t sc; int8_t d; uint8_t f; int16_t bm; };
vector<TT> tt(1 << 21);
struct Win { int cells[5]; uint8_t dir; };
vector<Win> wins;
vector<vector<int>> cw;
int wc[2][2048];
const int DR[4]={0,1,1,1}, DC[4]={1,0,1,-1}, INF=30000, WIN_SC=25000;

void init_b(int w, int l) {
    W=w; L=l; N=w*l; memset(bd,0,sizeof(bd)); cur_hash=0;
    mt19937_64 rng(0xabc123ULL ^ (w*97+l));
    for(int i=0;i<N;i++){ ZOB[0][i]=rng(); ZOB[1][i]=rng(); }
    wins.clear(); cw.assign(N,{});
    for(int r=0;r<W;r++) for(int c=0;c<L;c++) for(int d=0;d<4;d++){
        int r4=r+DR[d]*4, c4=c+DC[d]*4;
        if(r4<0||r4>=W||c4<0||c4>=L) continue;
        Win wi{{},(uint8_t)d}; int id=wins.size();
        for(int k=0;k<5;k++){ int ci=(r+DR[d]*k)*L+(c+DC[d]*k); wi.cells[k]=ci; cw[ci].push_back(id); }
        wins.push_back(wi);
    }
    memset(wc,0,sizeof(wc)); memset(tt.data(),0,tt.size()*sizeof(TT));
}
inline void place(int ci, int p){ bd[ci]=p+1; cur_hash^=ZOB[p][ci]; for(int w:cw[ci]) wc[p][w]++; }
inline void unplace(int ci, int p){ bd[ci]=0; cur_hash^=ZOB[p][ci]; for(int w:cw[ci]) wc[p][w]--; }
inline bool won(int ci, int p){ for(int w:cw[ci]) if(wc[p][w]>=5) return true; return false; }

int eval_p(int stm) {
    int opp=1-stm, sc=0, s4=0, o4=0;
    const int WT[5]={0,2,20,180,2000};
    for(size_t i=0;i<wins.size();i++){
        int cs=wc[stm][i], co=wc[opp][i]; if(cs&&co) continue;
        if(cs){ if(cs>=4) s4++; sc+=WT[cs]; }
        else if(co){ if(co>=4) o4++; sc-=WT[co]; }
    }
    if(s4) return WIN_SC-10; if(o4>=2) return -(WIN_SC-20);
    return sc;
}
int prio(int ci, int stm) {
    int opp=1-stm, s=0, o4=0, s3=0, o3=0;
    for(int w:cw[ci]){
        int cs=wc[stm][w], co=wc[opp][w]; if(cs&&co) continue;
        if(cs==4) return 2000000; if(co==4) o4++;
        if(cs==3&&!co) s3++; if(co==3&&!cs) o3++;
        if(!co) s+=(cs==0?1:cs==1?6:cs==2?35:260);
        if(!cs) s+=(co==0?1:co==1?5:co==2?30:220);
    }
    if(o4) s+=1000000; if(s3>=2) s+=80000; if(o3>=2) s+=60000;
    return s;
}
int gen(int stm, int* out, int mk) {
    int opp=1-stm, nb=0; uint8_t seen[256]={};
    for(size_t i=0;i<wins.size();i++){
        int cs=wc[stm][i], co=wc[opp][i];
        if(cs==4&&!co) for(int k=0;k<5;k++) if(!bd[wins[i].cells[k]]){ out[0]=wins[i].cells[k]; return 1; }
        if(co==4&&!cs) for(int k=0;k<5;k++){ int c=wins[i].cells[k]; if(!bd[c]&&!seen[c]){ seen[c]=1; out[nb++]=c; } }
    }
    if(nb) return nb;
    pair<int,int> cs[256]; int nc=0;
    for(int r=0;r<W;r++) for(int c=0;c<L;c++){
        int ci=r*L+c; if(bd[ci]) continue;
        bool near=false;
        for(int dr=-2;dr<=2&&!near;dr++){ int nr=r+dr; if(nr<0||nr>=W) continue;
            for(int dc=-2;dc<=2;dc++){ int nc2=c+dc; if(nc2<0||nc2>=L) continue;
                if(bd[nr*L+nc2]){ near=true; break; } } }
        if(near) cs[nc++]={prio(ci,stm),ci};
    }
    if(!nc){ out[0]=(W/2)*L+L/2; return 1; }
    int k=min(nc,mk); partial_sort(cs,cs+k,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
    for(int i=0;i<k;i++) out[i]=cs[i].second; return k;
}
int ab(int d, int a, int b, int stm, int ply, int mk) {
    if((++nodes&4095)==0 && chrono::steady_clock::now()>=deadline){ stop_flag=true; return 0; }
    int opp=1-stm;
    for(size_t i=0;i<wins.size();i++) if(wc[stm][i]==4&&!wc[opp][i]) return WIN_SC-ply;
    if(d<=0) return eval_p(stm);
    int oa=a; TT& te=tt[cur_hash&(tt.size()-1)]; int ttm=-1;
    if(te.f&&te.key==cur_hash){ ttm=te.bm; if(te.d>=d){ int s=te.sc;
        if(s>WIN_SC-200) s-=ply; else if(s<-WIN_SC+200) s+=ply;
        if(te.f==1) return s; if(te.f==2&&s>=b) return s; if(te.f==3&&s<=a) return s; } }
    int mv[64], nm=gen(stm,mv,mk);
    if(ttm>=0&&nm>1) for(int i=1;i<nm;i++) if(mv[i]==ttm){ swap(mv[0],mv[i]); break; }
    int best=-INF, bm=mv[0];
    for(int i=0;i<nm;i++){
        place(mv[i],stm);
        int s = won(mv[i],stm) ? WIN_SC-ply : (i==0 ? -ab(d-1,-b,-a,opp,ply+1,mk) :
            [&](){ int t=-ab(d-1,-a-1,-a,opp,ply+1,mk); return (!stop_flag&&t>a&&t<b)?-ab(d-1,-b,-a,opp,ply+1,mk):t; }());
        unplace(mv[i],stm);
        if(stop_flag) return 0;
        if(s>best){ best=s; bm=mv[i]; } if(best>a) a=best; if(a>=b) break;
    }
    if(!stop_flag){ int st=best; if(st>WIN_SC-200) st+=ply; else if(st<-WIN_SC+200) st-=ply;
        te={cur_hash,(int16_t)st,(int8_t)d,(uint8_t)(best<=oa?3:best>=b?2:1),(int16_t)bm}; }
    return best;
}
int best_atk(double secs, int mk, int& out_d, int& out_s) {
    nodes=0; stop_flag=false;
    deadline=chrono::steady_clock::now()+chrono::milliseconds((int)(secs*1000));
    int lm=-1, ld=0, ls=0;
    for(int d=1;d<=30;d++){
        int s=ab(d,-INF,INF,0,0,mk); if(stop_flag) break;
        ls=s; ld=d; TT& te=tt[cur_hash&(tt.size()-1)]; if(te.key==cur_hash) lm=te.bm;
        if(abs(s)>WIN_SC-200) break;
    }
    if(lm<0){ int mv[64]; gen(0,mv,mk); lm=mv[0]; }
    out_d=ld; out_s=ls; return lm;
}
int def_es(int hboost) {
    for(size_t i=0;i<wins.size();i++) if(wc[1][i]==4&&!wc[0][i]) for(int k=0;k<5;k++) if(!bd[wins[i].cells[k]]) return wins[i].cells[k];
    for(size_t i=0;i<wins.size();i++) if(wc[0][i]==4&&!wc[1][i]) for(int k=0;k<5;k++) if(!bd[wins[i].cells[k]]) return wins[i].cells[k];
    int best=-1, bm=-1;
    for(int ci=0;ci<N;ci++){
        if(bd[ci]) continue;
        int sv=0;
        for(int w:cw[ci]) if(!wc[1][w]){ int wt=(1<<wc[0][w]); if(hboost&&wins[w].dir==0&&wc[0][w]>=2) wt*=hboost; sv+=wt; }
        if(hboost && (ci/L)==W/2) sv+=1;
        if(sv>best){ best=sv; bm=ci; }
    }
    return bm;
}
void run_one(int w, int l, int r0, int hb, double secs) {
    init_b(w,l); place(r0*l+l/2, 0);
    int win=-1, ply=1, ld=0, ls=0;
    for(; ply<N; ply++){
        int m = (ply%2==0) ? best_atk(secs,16,ld,ls) : def_es(hb);
        if(m<0||bd[m]) break;
        place(m, ply%2);
        if(won(m, ply%2)){ win=ply%2; ply++; break; }
    }
    cout << "S_"<<w<<"("<<w<<"x"<<l<<") y="<<r0<<" ["<<(hb?"row2_ES":"pure_ES")<<"]: "
         << (win==0?"BLACK WON!":win==1?"WHITE WON!":"FULL-BOARD DRAW!")
         << " ply="<<ply<<"/"<<N<<" (last_d="<<ld<<" sc="<<ls<<")" << endl;
    if(w==5 && l==15 && win==0){
        cout << "FINAL BOARD (X=B, O=W):\n";
        for(int r=0;r<W;r++){ for(int c=0;c<L;c++) cout << (bd[r*L+c]==1?'X':bd[r*L+c]==2?'O':'.') << ' '; cout << "\n"; }
        // Show winning 5-in-a-row line(s)
        for(size_t i=0;i<wins.size();i++) if(wc[0][i]>=5){
            cout << "WIN LINE dir=" << (int)wins[i].dir << ": ";
            for(int k=0;k<5;k++) cout << "("<<wins[i].cells[k]/L<<","<<wins[i].cells[k]%L<<") ";
            cout << "\n";
        }
    }
}
int main(){
    run_one(5, 15, 2, 0, 0.35);
    run_one(5, 15, 2, 3, 0.35);
    return 0;
    for(int w : {5, 6, 7, 8}) {
        run_one(w, 15, w/2, 0, 0.35);
        run_one(w, 15, w/2, 3, 0.35);
    }
    // Also FULL BOARD 5x19 center & edge!
    run_one(5, 19, 0, 3, 0.25);
    run_one(5, 19, 2, 3, 0.25);
    return 0;
}
