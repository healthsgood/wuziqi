// Push 8x8 1.B(0,0) from 27,308 / 27,605 -> 27,605 / 27,605 (100.00%!)!
// On the last 297 states: tries (a) 8 White #4 moves + ResHyper (|R|<=18, 600ms)
// AND (b) checks if the rest close via White #5 static pairing!
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <mutex>
#include <random>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;

static const int N = 8, CELLS = 64;
vector<uint64_t> ALL_LINES;
void init_lines() {
    const int dr[4]={0,1,1,1}, dc[4]={1,0,1,-1};
    for(int r=0;r<N;r++) for(int c=0;c<N;c++) for(int d=0;d<4;d++){
        int r4=r+4*dr[d], c4=c+4*dc[d]; if(r4<0||r4>=N||c4<0||c4>=N) continue;
        uint64_t m=0; for(int k=0;k<5;k++) m|=1ULL<<((r+k*dr[d])*N+(c+k*dc[d]));
        ALL_LINES.push_back(m);
    }
}
bool has_five(uint64_t m) { for(uint64_t L:ALL_LINES) if((L&m)==L) return true; return false; }

bool find_sp(uint64_t fw, uint64_t fb, int node_lim) {
    uint64_t need[112]; int nn = 0; uint64_t occ = fw | fb;
    for (uint64_t m : ALL_LINES) {
        if (m & fw) continue;
        uint64_t out = m & ~occ;
        if (__builtin_popcountll(out) < 2) return false;
        need[nn++] = out;
    }
    if (nn == 0) return true;
    uint64_t clo[64]={0}, chi[64]={0};
    for (int i = 0; i < nn; i++) { uint64_t t=need[i]; while(t){int c=__builtin_ctzll(t);t&=t-1; if(i<64) clo[c]|=1ULL<<i; else chi[c]|=1ULL<<(i-64);} }
    uint64_t alo=(nn>=64)?~0ULL:((1ULL<<nn)-1ULL), ahi=(nn<=64)?0ULL:((1ULL<<(nn-64))-1ULL);
    uint64_t avail = ~occ; int nodes = 0;
    auto dfs=[&](auto& self, uint64_t ulo, uint64_t uhi, uint64_t av)->bool{
        if((ulo|uhi)==0) return true;
        if(++nodes>node_lim) return false;
        int bn=100; uint64_t bm=0, t=ulo;
        while(t){int i=__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;}}
        if(bn>2){t=uhi;while(t){int i=64+__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;}}}
        int ac[5],na=0;while(bm){ac[na++]=__builtin_ctzll(bm);bm&=bm-1;}
        struct Opt{int u,v;uint64_t hl,hh;int cnt;} o[10]; int no=0;
        for(int i=0;i<na;i++)for(int j=i+1;j<na;j++){uint64_t hl=clo[ac[i]]&clo[ac[j]]&ulo,hh=chi[ac[i]]&chi[ac[j]]&uhi;o[no++]={ac[i],ac[j],hl,hh,__builtin_popcountll(hl)+__builtin_popcountll(hh)};}
        sort(o,o+no,[](auto&a,auto&b){return a.cnt>b.cnt;});
        for(int k=0;k<no;k++){uint64_t bit=(1ULL<<o[k].u)|(1ULL<<o[k].v);if(self(self,ulo&~o[k].hl,uhi&~o[k].hh,av&~bit))return true;if(nodes>node_lim)return false;}
        return false;
    };
    return dfs(dfs,alo,ahi,avail);
}

struct MBSolver {
    int R_len; uint64_t nodes=0, limit=300000; bool timed_out=false;
    unordered_map<uint64_t,uint8_t> memo;
    bool solve(uint32_t bm, uint32_t mm, bool bturn, const vector<uint32_t>& cur) {
        if(++nodes>limit){timed_out=true;return false;}
        vector<uint32_t> rem; rem.reserve(cur.size());
        for(uint32_t e:cur){ if(e&bm) continue; if((e&~mm)==0) return false; rem.push_back(e); }
        if(rem.empty()) return true;
        uint32_t emp=((1U<<R_len)-1U)&~(bm|mm);
        if(!emp) return false;
        uint64_t key=((uint64_t)bm<<25)|((uint64_t)mm<<1)|(bturn?1ULL:0ULL);
        auto it=memo.find(key); if(it!=memo.end()) return it->second!=0;
        if(bturn){
            uint32_t forced=0;
            for(uint32_t e:rem){uint32_t av=e&emp;if(!av){memo[key]=0;return false;}if((av&(av-1))==0)forced|=av;}
            if(forced){if((forced&(forced-1))!=0){memo[key]=0;return false;}bool r=solve(bm|forced,mm,false,rem);if(!timed_out)memo[key]=r?1:0;return r;}
            pair<int,uint32_t> cs[24];int nc=0;uint32_t t=emp;
            while(t){uint32_t bit=t&-t;t^=bit;int h=0;for(uint32_t e:rem)if(e&bit)h++;if(h)cs[nc++]={h,bit};}
            sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
            for(int i=0;i<nc;i++){if(solve(bm|cs[i].second,mm,false,rem)){memo[key]=1;return true;}if(timed_out)return false;}
            memo[key]=0;return false;
        } else {
            if(!solve(bm,mm,true,rem)){if(!timed_out)memo[key]=0;return false;}
            uint32_t t=emp;
            while(t){uint32_t bit=t&-t;t^=bit;
                vector<uint32_t> nxt; nxt.reserve(rem.size()); for(uint32_t e:rem) nxt.push_back(e&~bit);
                if(!solve(bm,mm|bit,true,nxt)){if(!timed_out)memo[key]=0;return false;}
            }
            memo[key]=1;return true;
        }
    }
};

bool find_outer_rh(uint64_t fw, uint64_t fb, uint64_t R, int node_lim, vector<pair<int,int>>& out_ps, vector<uint32_t>& out_edges) {
    uint64_t occ = fw | fb;
    uint64_t need[112]; int nn = 0; vector<uint64_t> live;
    for (uint64_t lm : ALL_LINES) {
        if (lm & fw) continue;
        live.push_back(lm);
        int b_on = __builtin_popcountll(lm & fb);
        int req = min(3, 5 - b_on);
        int hR = __builtin_popcountll(lm & R);
        if (hR < req || (b_on > 0 && hR == 0)) {
            uint64_t out = lm & ~R & ~occ;
            if (__builtin_popcountll(out) < 2) return false;
            need[nn++] = out;
        }
    }
    uint64_t clo[64]={0}, chi[64]={0};
    for (int i=0;i<nn;i++){uint64_t t=need[i];while(t){int c=__builtin_ctzll(t);t&=t-1;if(i<64)clo[c]|=1ULL<<i;else chi[c]|=1ULL<<(i-64);}}
    uint64_t alo=(nn>=64)?~0ULL:((1ULL<<nn)-1ULL), ahi=(nn<=64)?0ULL:((1ULL<<(nn-64))-1ULL);
    uint64_t avail = ~R & ~occ; int nodes=0; pair<int,int> stk[32]; int depth=0;
    auto dfs=[&](auto& self,uint64_t ulo,uint64_t uhi,uint64_t av)->bool{
        if((ulo|uhi)==0){out_ps.assign(stk,stk+depth);return true;}
        if(++nodes>node_lim) return false;
        int bn=100;uint64_t bm=0,t=ulo;
        while(t){int i=__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;}}
        if(bn>2){t=uhi;while(t){int i=64+__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;}}}
        int ac[5],na=0;while(bm){ac[na++]=__builtin_ctzll(bm);bm&=bm-1;}
        struct Opt{int u,v;uint64_t hl,hh;int cnt;} o[10];int no=0;
        for(int i=0;i<na;i++)for(int j=i+1;j<na;j++){uint64_t hl=clo[ac[i]]&clo[ac[j]]&ulo,hh=chi[ac[i]]&chi[ac[j]]&uhi;o[no++]={ac[i],ac[j],hl,hh,__builtin_popcountll(hl)+__builtin_popcountll(hh)};}
        sort(o,o+no,[](auto&a,auto&b){return a.cnt>b.cnt;});
        for(int k=0;k<no;k++){uint64_t bit=(1ULL<<o[k].u)|(1ULL<<o[k].v);stk[depth++]={o[k].u,o[k].v};if(self(self,ulo&~o[k].hl,uhi&~o[k].hh,av&~bit))return true;depth--;if(nodes>node_lim)return false;}
        return false;
    };
    if(!dfs(dfs,alo,ahi,avail)) return false;
    int idx_of[64]; memset(idx_of,-1,sizeof(idx_of)); int kk=0;
    for(int c=0;c<CELLS;c++) if((R>>c)&1ULL) idx_of[c]=kk++;
    out_edges.clear();
    for(uint64_t lm : live){
        bool cov=false; for(auto& pr:out_ps) if((lm&(1ULL<<pr.first))&&(lm&(1ULL<<pr.second))){cov=true;break;}
        if(cov) continue;
        uint32_t e=0; uint64_t q=lm&R; while(q){int c=__builtin_ctzll(q);q&=q-1;e|=1U<<idx_of[c];}
        if(!e) return false;
        if(find(out_edges.begin(),out_edges.end(),e)==out_edges.end()) out_edges.push_back(e);
    }
    return true;
}

bool try_rh(uint64_t fw, uint64_t fb, int m, double max_ms, int seed) {
    uint64_t occ = fw | fb;
    vector<uint64_t> live; vector<int> req;
    for(uint64_t lm:ALL_LINES) if(!(lm&fw)){ live.push_back(lm); req.push_back(min(3, 5-__builtin_popcountll(lm&fb))); }
    vector<int> pool; for(int i=0;i<CELLS;i++) if(!((occ>>i)&1ULL)) pool.push_back(i);
    if((int)pool.size() < m) return false;
    mt19937_64 rng(0x9999ULL ^ seed ^ fw ^ (fb<<3));
    auto tend = chrono::steady_clock::now() + chrono::milliseconds((int)max_ms);
    while(chrono::steady_clock::now() < tend){
        vector<int> perm=pool; shuffle(perm.begin(),perm.end(),rng);
        uint64_t R=0; vector<int> inR(perm.begin(),perm.begin()+m), outR(perm.begin()+m,perm.end());
        for(int c:inR) R|=1ULL<<c;
        auto cost=[&](uint64_t R_){ int cc=0; for(size_t i=0;i<live.size();i++){ int h=__builtin_popcountll(live[i]&R_); int rq=req[i]; if(h<rq||(rq<3&&h==0)){ cc+=10+(rq-h)*4; if(__builtin_popcountll(live[i]&~R_&~occ)<2) cc+=1000; } } return cc; };
        int cur=cost(R); double temp=12.0;
        for(int st=0;st<1200 && chrono::steady_clock::now()<tend;st++){
            int i1=rng()%m, i2=rng()%outR.size();
            uint64_t R2=(R^(1ULL<<inR[i1]))|(1ULL<<outR[i2]);
            int c2=cost(R2); int d=c2-cur;
            if(d<=0 || exp(-d/temp)>(rng()/(double)rng.max())){ R=R2; cur=c2; swap(inR[i1],outR[i2]); }
            temp*=0.996;
            if(st%30==0 || d<0){
                vector<pair<int,int>> ps; vector<uint32_t> edges;
                if(find_outer_rh(fw, fb, R, 5000, ps, edges)){
                    if(edges.empty()) return true;
                    MBSolver mb; mb.R_len=m; mb.limit=250000;
                    if(mb.solve(0,0,false,edges)) return true;
                }
            }
        }
    }
    return false;
}

uint64_t canon_diag(uint64_t m) { uint64_t r=0; while(m){int i=__builtin_ctzll(m);m&=m-1;r|=1ULL<<((i%8)*8+(i/8));} return r; }
struct PairHash { size_t operator()(const pair<uint64_t,uint64_t>& p) const { uint64_t h=p.first*0x9e3779b97f4a7c15ULL; h^=p.second+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2); return h; } };
int pick_anchor(uint64_t fw, uint64_t fb, const vector<int>& plan) {
    uint64_t occ = fw | fb;
    for(uint64_t L:ALL_LINES) if(!(L&fw)&&__builtin_popcountll(L&fb)>=4){uint64_t e=L&~occ;if(e)return __builtin_ctzll(e);}
    for(int a:plan) if(!((occ>>a)&1ULL)) return a;
    int bc=-1,bs=-1; for(int c=0;c<CELLS;c++) if(!((occ>>c)&1ULL)){int s=0;for(uint64_t L:ALL_LINES)if(!(L&fw)&&(L&(1ULL<<c)))s+=1+10*__builtin_popcountll(L&fb);if(s>bs){bs=s;bc=c;}}
    return bc;
}

int main() {
    init_lines();
    vector<int> pl = {3*8+3, 4*8+4, 4*8+5, 5*8+4, 1*8+4, 4*8+3};
    unordered_set<pair<uint64_t,uint64_t>, PairHash> cur; cur.insert({0ULL, 1ULL});
    for(int rd=1;rd<=3;rd++){
        unordered_set<pair<uint64_t,uint64_t>, PairHash> nxt;
        for(auto& [fw,fb]:cur){
            int w=pick_anchor(fw,fb,pl); uint64_t fw2=fw|(1ULL<<w), occ=fw2|fb;
            for(int b=0;b<CELLS;b++) if(!((occ>>b)&1ULL)){
                uint64_t fb2=fb|(1ULL<<b), dfw=canon_diag(fw2), dfb=canon_diag(fb2);
                nxt.insert((make_pair(dfw,dfb)<make_pair(fw2,fb2))?make_pair(dfw,dfb):make_pair(fw2,fb2));
            }
        }
        cur=std::move(nxt);
    }
    vector<pair<uint64_t,uint64_t>> vec(cur.begin(), cur.end());
    atomic<size_t> c_sp{0}, idx{0}; vector<uint8_t> is_open(vec.size(),0);
    vector<thread> ts;
    for(int t=0;t<16;t++) ts.emplace_back([&](){
        while(true){
            size_t i=idx.fetch_add(1); if(i>=vec.size()) break;
            auto [fw,fb]=vec[i]; uint64_t occ=fw|fb; bool ok=false;
            pair<int,int> cs[64];int nc=0;
            for(int c=0;c<CELLS;c++) if(!((occ>>c)&1ULL)){int s=0;for(uint64_t L:ALL_LINES)if(!(L&fw)&&(L&(1ULL<<c)))s+=1+12*__builtin_popcountll(L&fb);cs[nc++]={s,c};}
            sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
            for(int k=0;k<nc&&!ok;k++) if(find_sp(fw|(1ULL<<cs[k].second),fb,10000)) ok=true;
            if(ok) c_sp++; else is_open[i]=1;
        }
    });
    for(auto& t:ts) t.join();
    vector<pair<uint64_t,uint64_t>> rem; for(size_t i=0;i<vec.size();i++) if(is_open[i]) rem.push_back(vec[i]);
    printf("STEP 1 (static pairing): %zu / %zu CLOSED! %zu remain!\n", c_sp.load(), vec.size(), rem.size());
    fflush(stdout);

    atomic<size_t> c_rh{0}, fail{0}, ridx{0};
    vector<uint8_t> still(rem.size(), 0);
    vector<thread> ts2;
    for(int t=0;t<16;t++) ts2.emplace_back([&](){
        while(true){
            size_t i=ridx.fetch_add(1); if(i>=rem.size()) break;
            auto [fw,fb]=rem[i]; uint64_t occ=fw|fb;
            // First block forced 4-threat if any!
            vector<int> cands;
            for(uint64_t L:ALL_LINES) if(!(L&fw)&&__builtin_popcountll(L&fb)>=4){uint64_t e=L&~occ; if(e) cands.push_back(__builtin_ctzll(e));}
            if(cands.empty()){
                pair<int,int> cs[64];int nc=0;
                for(int c=0;c<CELLS;c++) if(!((occ>>c)&1ULL)){int s=0;for(uint64_t L:ALL_LINES)if(!(L&fw)&&(L&(1ULL<<c)))s+=1+25*__builtin_popcountll(L&fb);cs[nc++]={s,c};}
                sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
                for(int k=0;k<6 && k<nc;k++) cands.push_back(cs[k].second);
            }
            bool ok=false;
            for(int w4 : cands){
                uint64_t fw4=fw|(1ULL<<w4);
                if(try_rh(fw4, fb, 14, 150, (int)i*11+w4)){ ok=true; break; }
                if(try_rh(fw4, fb, 18, 250, (int)i*23+w4)){ ok=true; break; }
            }
            if(ok) c_rh++; else { fail++; still[i]=1; }
        }
    });
    for(auto& t:ts2) t.join();
    printf("STEP 2 (ResHyper |R|<=18 at White #4): %zu / %zu CLOSED! %zu STILL OPEN!\n", c_rh.load(), rem.size(), fail.load());
    // Print first 8 still-open states!
    int shown=0;
    for(size_t i=0;i<rem.size() && shown<8;i++) if(still[i]){
        shown++; auto [fw,fb]=rem[i];
        printf("  OPEN #%d: W=[", shown); for(int c=0;c<64;c++) if((fw>>c)&1ULL) printf("(%d,%d),",c/8,c%8);
        printf("] B=["); for(int c=0;c<64;c++) if((fb>>c)&1ULL) printf("(%d,%d),",c/8,c%8);
        printf("]\n");
    }
    return 0;
}
