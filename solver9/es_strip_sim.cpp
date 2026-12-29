
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
int W = 5, L, N;
struct Win { uint64_t mask; int cells[5]; };
vector<Win> wins;
vector<vector<int>> cw;
void init(int w, int l) {
    W=w; L=l; N=w*l; wins.clear(); cw.assign(N,{});
    const int DR[4]={0,1,1,1}, DC[4]={1,0,1,-1};
    for(int r=0;r<W;r++) for(int c=0;c<L;c++) for(int d=0;d<4;d++){
        int r4=r+DR[d]*4, c4=c+DC[d]*4;
        if(r4<0||r4>=W||c4<0||c4>=L) continue;
        Win wi{0,{}}; int id=wins.size();
        for(int k=0;k<5;k++){ int ci=(r+DR[d]*k)*L+(c+DC[d]*k); wi.mask|=1ULL<<ci; wi.cells[k]=ci; cw[ci].push_back(id); }
        wins.push_back(wi);
    }
}
int es_sum(uint64_t opp, uint64_t defn) {
    int s=0; for(auto &wi:wins) if(!(wi.mask&defn)) s+=1<<__builtin_popcountll(wi.mask&opp); return s;
}
// Simulate Beck's / greedy-ES defender on 5 x L against a greedy-ES attacker!
// Defender always picks the move reducing ES the most; attacker picks the move increasing ES the most!
void sim_es_game(int w, int l) {
    init(w, l);
    uint64_t opp=0, defn=0;
    int max_es = 0, max_threat = 0;
    for(int ply=0; ply<N; ply++){
        if(ply%2==0) { // attacker maximizes ES
            int best=-1, bm=-1;
            for(int ci=0; ci<N; ci++){
                if((opp|defn)&(1ULL<<ci)) continue;
                int v = es_sum(opp|(1ULL<<ci), defn);
                if(v>best){ best=v; bm=ci; }
            }
            opp |= 1ULL<<bm;
        } else { // defender minimizes ES
            int best=1e9, bm=-1;
            for(int ci=0; ci<N; ci++){
                if((opp|defn)&(1ULL<<ci)) continue;
                int v = es_sum(opp, defn|(1ULL<<ci));
                if(v<best){ best=v; bm=ci; }
            }
            defn |= 1ULL<<bm;
        }
        int cur = es_sum(opp, defn);
        if(ply%2==1 && cur>max_es) max_es=cur;
        for(auto &wi:wins) if(!(wi.mask&defn)) max_threat = max(max_threat, __builtin_popcountll(wi.mask&opp));
        if(max_threat>=5) { cout << w<<"x"<<l<<" ATTACKER WON at ply "<<ply+1<<"\n"; return; }
    }
    cout << w<<"x"<<l<<" DRAW! max_es_after_def="<<max_es<<" max_opp_in_unblocked="<<max_threat<<"\n";
}
int main(){
    for(int l : {5,6,7,8,9,10,11,12}) sim_es_game(5, l);
    for(int l : {6,7,8,9,10}) sim_es_game(6, l);
    return 0;
}
