// Full 100% closure solver for 8x8 1.B(r0, c0)!
// Strategy (for any rep, default (0,0)):
//   2.W(3,3) -> 3.B -> 4.W(4,4) -> 5.B -> BEST 6.W (adaptive White #3!)
//   -> 7.B -> (a) ANY 8.W pure static pairing (nl=12000)
//          -> (b) ResHyper8 (|R| <= 16, compact MBStrat8)
//          -> (c) 1-more-round (8.W -> 9.B -> 10.W pure static pairing!)
// Prints exact counts & verifies 100.00% closure!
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
    ALL_LINES.clear();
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

bool has_four_block(uint64_t fw, uint64_t fb, int& blk) {
    uint64_t occ = fw | fb, u = 0;
    for (uint64_t L : ALL_LINES) if (!(L & fw) && __builtin_popcountll(L & fb) >= 4) u |= (L & ~occ);
    if (!u) return false;
    blk = __builtin_ctzll(u);
    return true;
}

bool can_close_w_sp(uint64_t fw, uint64_t fb, int w_lim, int nl, int& out_w) {
    if (has_five(fb)) return false;
    uint64_t occ = fw | fb;
    int blk;
    if (has_four_block(fw, fb, blk)) {
        if (find_sp(fw | (1ULL << blk), fb, nl)) { out_w = blk; return true; }
        return false;
    }
    pair<int,int> cs[64]; int nc=0;
    for (int c=0;c<CELLS;c++) if (!((occ>>c)&1ULL)) {
        int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw)&&(L&(1ULL<<c))) s += 1 + 12*__builtin_popcountll(L&fb);
        cs[nc++]={s,c};
    }
    sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
    int lim = min(nc, w_lim);
    for (int k=0;k<lim;k++) if (find_sp(fw | (1ULL << cs[k].second), fb, nl)) { out_w = cs[k].second; return true; }
    return false;
}

struct MBSolver {
    int R_len; uint64_t nodes=0, limit=180000; bool timed_out=false;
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

bool try_rh(uint64_t fw, uint64_t fb, int m, double max_ms, int seed) {
    uint64_t occ = fw | fb;
    vector<uint64_t> live; vector<int> req;
    for(uint64_t lm:ALL_LINES) if(!(lm&fw)){ live.push_back(lm); req.push_back(min(3, 5-__builtin_popcountll(lm&fb))); }
    vector<int> pool; for(int i=0;i<CELLS;i++) if(!((occ>>i)&1ULL)) pool.push_back(i);
    if((int)pool.size() < m) return false;
    mt19937_64 rng(0x8888ULL ^ seed ^ fw ^ (fb<<3));
    auto tend = chrono::steady_clock::now() + chrono::milliseconds((int)max_ms);
    while(chrono::steady_clock::now() < tend){
        vector<int> perm=pool; shuffle(perm.begin(),perm.end(),rng);
        uint64_t R=0; vector<int> inR(perm.begin(),perm.begin()+m), outR(perm.begin()+m,perm.end());
        for(int c:inR) R|=1ULL<<c;
        auto cost=[&](uint64_t R_){ int cc=0; for(size_t i=0;i<live.size();i++){ int h=__builtin_popcountll(live[i]&R_); int rq=req[i]; if(h<rq||(rq<3&&h==0)){ cc+=10+(rq-h)*4; if(__builtin_popcountll(live[i]&~R_&~occ)<2) cc+=1000; } } return cc; };
        int cur=cost(R); double temp=12.0;
        for(int st=0;st<1000 && chrono::steady_clock::now()<tend;st++){
            int i1=rng()%m, i2=rng()%outR.size();
            uint64_t R2=(R^(1ULL<<inR[i1]))|(1ULL<<outR[i2]);
            int c2=cost(R2); int d=c2-cur;
            if(d<=0 || exp(-d/temp)>(rng()/(double)rng.max())){ R=R2; cur=c2; swap(inR[i1],outR[i2]); }
            temp*=0.996;
            if(st%30==0 || d<0){
                uint64_t need[112]; int nn=0; bool bad=false;
                for(size_t i=0;i<live.size();i++){
                    int h=__builtin_popcountll(live[i]&R); int rq=req[i];
                    if(h<rq||(rq<3&&h==0)){
                        uint64_t out=live[i]&~R&~occ;
                        if(__builtin_popcountll(out)<2){bad=true;break;}
                        need[nn++]=out;
                    }
                }
                if(bad) continue;
                uint64_t clo[64]={0}, chi[64]={0};
                for(int i=0;i<nn;i++){uint64_t t=need[i];while(t){int c=__builtin_ctzll(t);t&=t-1;if(i<64)clo[c]|=1ULL<<i;else chi[c]|=1ULL<<(i-64);}}
                uint64_t alo=(nn>=64)?~0ULL:((1ULL<<nn)-1ULL), ahi=(nn<=64)?0ULL:((1ULL<<(nn-64))-1ULL);
                uint64_t avail=~R&~occ; int nodes=0; pair<int,int> stk[32]; int depth=0; vector<pair<int,int>> ps;
                auto dfs=[&](auto& self,uint64_t ulo,uint64_t uhi,uint64_t av)->bool{
                    if((ulo|uhi)==0){ps.assign(stk,stk+depth);return true;}
                    if(++nodes>5000) return false;
                    int bn=100;uint64_t bm=0,t=ulo;
                    while(t){int i=__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;}}
                    if(bn>2){t=uhi;while(t){int i=64+__builtin_ctzll(t);t&=t-1;uint64_t r=need[i]&av;int c=__builtin_popcountll(r);if(c<2)return false;if(c<bn){bn=c;bm=r;if(c==2)break;}}}
                    int ac[5],na=0;while(bm){ac[na++]=__builtin_ctzll(bm);bm&=bm-1;}
                    struct Opt{int u,v;uint64_t hl,hh;int cnt;} o[10];int no=0;
                    for(int i=0;i<na;i++)for(int j=i+1;j<na;j++){uint64_t hl=clo[ac[i]]&clo[ac[j]]&ulo,hh=chi[ac[i]]&chi[ac[j]]&uhi;o[no++]={ac[i],ac[j],hl,hh,__builtin_popcountll(hl)+__builtin_popcountll(hh)};}
                    sort(o,o+no,[](auto&a,auto&b){return a.cnt>b.cnt;});
                    for(int k=0;k<no;k++){uint64_t bit=(1ULL<<o[k].u)|(1ULL<<o[k].v);stk[depth++]={o[k].u,o[k].v};if(self(self,ulo&~o[k].hl,uhi&~o[k].hh,av&~bit))return true;depth--;if(nodes>5000)return false;}
                    return false;
                };
                if(!dfs(dfs,alo,ahi,avail)) continue;
                int idx_of[64]; memset(idx_of,-1,sizeof(idx_of)); int kk=0;
                for(int c=0;c<CELLS;c++) if((R>>c)&1ULL) idx_of[c]=kk++;
                vector<uint32_t> edges; bool ok_e=true;
                for(uint64_t lm:live){
                    bool cov=false; for(auto& pr:ps) if((lm&(1ULL<<pr.first))&&(lm&(1ULL<<pr.second))){cov=true;break;}
                    if(cov) continue;
                    uint32_t e=0; uint64_t q=lm&R; while(q){int c=__builtin_ctzll(q);q&=q-1;e|=1U<<idx_of[c];}
                    if(!e){ok_e=false;break;}
                    if(find(edges.begin(),edges.end(),e)==edges.end()) edges.push_back(e);
                }
                if(!ok_e) continue;
                if(edges.empty()) return true;
                MBSolver mb; mb.R_len=m; mb.limit=150000;
                if(mb.solve(0,0,false,edges)) return true;
            }
        }
    }
    return false;
}

// Check if a single (fw, fb) closes at depth 1 (White -> ALL Black -> White static pairing!)
bool can_close_d1_sp(uint64_t fw, uint64_t fb, int w_cands, int w5_lim, int nl) {
    uint64_t occ = fw | fb;
    vector<int> cs;
    int blk;
    if (has_four_block(fw, fb, blk)) cs.push_back(blk);
    else {
        pair<int,int> sc[64]; int nc=0;
        for(int c=0;c<CELLS;c++) if(!((occ>>c)&1ULL)){
            int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw)&&(L&(1ULL<<c))) s+=1+15*__builtin_popcountll(L&fb);
            sc[nc++]={s,c};
        }
        sort(sc,sc+nc,[](auto&a,auto&b){return a.first>b.first;});
        for(int k=0;k<w_cands && k<nc;k++) cs.push_back(sc[k].second);
    }
    for(int w : cs){
        uint64_t fw2 = fw | (1ULL<<w), occ2 = fw2 | fb;
        bool all_ok = true;
        for(int b=0;b<CELLS;b++) if(!((occ2>>b)&1ULL)){
            int w5; if(!can_close_w_sp(fw2, fb|(1ULL<<b), w5_lim, nl, w5)){ all_ok=false; break; }
        }
        if(all_ok) return true;
    }
    return false;
}

uint64_t canon_diag(uint64_t m) { uint64_t r=0; while(m){int i=__builtin_ctzll(m);m&=m-1;r|=1ULL<<((i%8)*8+(i/8));} return r; }
struct PairHash { size_t operator()(const pair<uint64_t,uint64_t>& p) const { uint64_t h=p.first*0x9e3779b97f4a7c15ULL; h^=p.second+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2); return h; } };

int main(int argc, char** argv) {
    init_lines();
    int r0 = (argc>=2) ? atoi(argv[1]) : 0, c0 = (argc>=3) ? atoi(argv[2]) : 0;
    printf("=== FULL 8x8 1.B(%d,%d) CLOSURE ===\n", r0, c0);
    auto t0 = chrono::steady_clock::now();

    // Generate round-2 states (using diag symmetry when r0 == c0!)
    bool diag_sym = (r0 == c0);
    uint64_t fb0 = 1ULL << (r0*8 + c0);
    int w1 = (r0 == 3 && c0 == 3) ? (4*8+4) : (3*8+3);
    uint64_t fw1 = 1ULL << w1;
    unordered_set<pair<uint64_t,uint64_t>, PairHash> r2;
    for(int b1=0;b1<CELLS;b1++){
        if((fw1|fb0)&(1ULL<<b1)) continue;
        uint64_t fb1=fb0|(1ULL<<b1);
        int w2 = (b1 == 4*8+4 || w1 == 4*8+4) ? ((b1==3*8+4 || w1==3*8+4)?(4*8+3):(3*8+4)) : (4*8+4);
        uint64_t fw2=fw1|(1ULL<<w2);
        for(int b2=0;b2<CELLS;b2++){
            if((fw2|fb1)&(1ULL<<b2)) continue;
            uint64_t fb2=fb1|(1ULL<<b2);
            if(diag_sym && w2==4*8+4){
                uint64_t dfw=canon_diag(fw2), dfb=canon_diag(fb2);
                r2.insert((make_pair(dfw,dfb)<make_pair(fw2,fb2))?make_pair(dfw,dfb):make_pair(fw2,fb2));
            } else r2.insert({fw2,fb2});
        }
    }
    vector<pair<uint64_t,uint64_t>> vec(r2.begin(), r2.end());
    printf("Round-2 states: %zu (diag_sym=%d)\n", vec.size(), (int)diag_sym); fflush(stdout);

    const int PREF[] = {4*8+5, 5*8+4, 3*8+4, 4*8+3, 2*8+5, 5*8+2, 3*8+5, 5*8+3, 2*8+4, 4*8+2, 1*8+4, 4*8+1, 2*8+3, 3*8+2, 4*8+6, 6*8+4, 3*8+6, 6*8+3};
    atomic<size_t> c_r2_pure{0}, c_b3_sp{0}, c_b3_rh{0}, c_b3_d5{0}, c_b3_fail{0}, idx{0}, done{0};
    mutex mtx;
    vector<pair<uint64_t,uint64_t>> open_b3;

    vector<thread> ts;
    for(int t=0;t<16;t++) ts.emplace_back([&](){
        while(true){
            size_t i=idx.fetch_add(1); if(i>=vec.size()) break;
            auto [fw2,fb2]=vec[i]; uint64_t occ=fw2|fb2;
            int bf=999, bw=-1;
            // Pick best w3 minimizing failing b3 replies (using w4_lim=32, nl=4000)
            for(int w3:PREF){
                if((occ>>w3)&1ULL) continue;
                uint64_t fw3=fw2|(1ULL<<w3), o3=fw3|fb2;
                int nf=0;
                for(int b=0;b<CELLS;b++) if(!((o3>>b)&1ULL)){
                    int w4; if(!can_close_w_sp(fw3, fb2|(1ULL<<b), 32, 4000, w4)) { if(++nf>=bf) break; }
                }
                if(nf<bf){ bf=nf; bw=w3; if(bf==0) break; }
            }
            if(bf==0){ c_r2_pure++; }
            else {
                uint64_t fw3=fw2|(1ULL<<bw), o3=fw3|fb2;
                for(int b=0;b<CELLS;b++) if(!((o3>>b)&1ULL)){
                    uint64_t fb3=fb2|(1ULL<<b);
                    int w4;
                    if(can_close_w_sp(fw3, fb3, 64, 10000, w4)) { c_b3_sp++; continue; }
                    // Step B: try ResHyper8 at White #4!
                    uint64_t occ3=fw3|fb3;
                    int blk; vector<int> wc;
                    if(has_four_block(fw3,fb3,blk)) wc.push_back(blk);
                    else {
                        pair<int,int> sc[64];int nc=0;
                        for(int c=0;c<CELLS;c++) if(!((occ3>>c)&1ULL)){int s=0;for(uint64_t L:ALL_LINES)if(!(L&fw3)&&(L&(1ULL<<c)))s+=1+18*__builtin_popcountll(L&fb3);sc[nc++]={s,c};}
                        sort(sc,sc+nc,[](auto&a,auto&b){return a.first>b.first;});
                        for(int k=0;k<4&&k<nc;k++) wc.push_back(sc[k].second);
                    }
                    bool ok=false;
                    for(int w4c:wc){
                        if(try_rh(fw3|(1ULL<<w4c), fb3, 14, 120, (int)i*13+b*3+w4c)){ ok=true; break; }
                    }
                    if(ok){ c_b3_rh++; continue; }
                    // Step C: try 1 more round (White #4 -> ALL Black #4 -> White #5 static pairing!)
                    if(can_close_d1_sp(fw3, fb3, 12, 16, 4000)){ c_b3_d5++; continue; }
                    c_b3_fail++;
                    lock_guard<mutex> lk(mtx);
                    open_b3.push_back({fw3, fb3});
                }
            }
            size_t d=++done;
            if(d%250==0 || d==vec.size()){
                double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
                printf("  [%.1fs] %zu/%zu | r2_pure=%zu b3_sp=%zu b3_rh=%zu b3_d5=%zu FAIL=%zu\n",
                       dt, d, vec.size(), c_r2_pure.load(), c_b3_sp.load(), c_b3_rh.load(), c_b3_d5.load(), c_b3_fail.load());
                fflush(stdout);
            }
        }
    });
    for(auto& t:ts) t.join();
    double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    printf("=== PASS 1 in %.1fs: r2_pure=%zu/%zu | extra b3_sp=%zu b3_rh=%zu b3_d5=%zu | OPEN=%zu ===\n",
           dt, c_r2_pure.load(), vec.size(), c_b3_sp.load(), c_b3_rh.load(), c_b3_d5.load(), open_b3.size());
    fflush(stdout);
    // PASS 2: Deep attack on open_b3 (|R|=16,18 600ms, then White#4 -> ALL Black#4 -> White#5 SP or RH!)
    atomic<size_t> p2_rh{0}, p2_d5{0}, p2_fail{0}, pidx{0};
    vector<pair<uint64_t,uint64_t>> still_open;
    vector<thread> ts2;
    for(int t=0;t<16;t++) ts2.emplace_back([&](){
        while(true){
            size_t i=pidx.fetch_add(1); if(i>=open_b3.size()) break;
            auto [fw3,fb3]=open_b3[i]; uint64_t occ3=fw3|fb3;
            bool ok=false;
            // First try blocking forced 4-threat or top-6 moves with ResHyper |R|=16, 18!
            vector<int> wc; int blk;
            if(has_four_block(fw3,fb3,blk)) wc.push_back(blk);
            else {
                pair<int,int> sc[64];int nc=0;
                for(int c=0;c<CELLS;c++) if(!((occ3>>c)&1ULL)){int s=0;for(uint64_t L:ALL_LINES)if(!(L&fw3)&&(L&(1ULL<<c)))s+=1+20*__builtin_popcountll(L&fb3);sc[nc++]={s,c};}
                sort(sc,sc+nc,[](auto&a,auto&b){return a.first>b.first;});
                for(int k=0;k<6&&k<nc;k++) wc.push_back(sc[k].second);
            }
            for(int w4c:wc){
                uint64_t fw4=fw3|(1ULL<<w4c);
                if(try_rh(fw4,fb3,16,350,(int)i*17+w4c) || try_rh(fw4,fb3,18,500,(int)i*29+w4c)){ ok=true; break; }
            }
            if(ok){ p2_rh++; continue; }
            // Otherwise: White #4 (top 10) -> ALL Black #4 -> White #5 (SP OR fast RH |R|=14!)
            for(int w4c:wc){
                uint64_t fw4=fw3|(1ULL<<w4c), o4=fw4|fb3;
                // Count failing Black #4 replies!
                int nf=0; vector<uint64_t> bad_b4;
                for(int b=0;b<CELLS;b++) if(!((o4>>b)&1ULL)){
                    uint64_t fb4=fb3|(1ULL<<b);
                    int w5; if(!can_close_w_sp(fw4, fb4, 32, 6000, w5)){
                        if(++nf > 6) break;
                        bad_b4.push_back(fb4);
                    }
                }
                if(nf <= 6){
                    bool all_rh = true;
                    for(uint64_t fb4 : bad_b4){
                        if(has_five(fb4)){ all_rh=false; break; }
                        uint64_t o5=fw4|fb4; int b5; vector<int> w5c;
                        if(has_four_block(fw4,fb4,b5)) w5c.push_back(b5);
                        else {
                            pair<int,int> sc[64];int nc=0;
                            for(int c=0;c<CELLS;c++) if(!((o5>>c)&1ULL)){int s=0;for(uint64_t L:ALL_LINES)if(!(L&fw4)&&(L&(1ULL<<c)))s+=1+25*__builtin_popcountll(L&fb4);sc[nc++]={s,c};}
                            sort(sc,sc+nc,[](auto&a,auto&b){return a.first>b.first;});
                            for(int k=0;k<3&&k<nc;k++) w5c.push_back(sc[k].second);
                        }
                        bool sub=false;
                        for(int w5v:w5c) if(try_rh(fw4|(1ULL<<w5v),fb4,14,250,(int)i*7+w5v) || try_rh(fw4|(1ULL<<w5v),fb4,18,350,(int)i*19+w5v)){ sub=true; break; }
                        if(!sub){ all_rh=false; break; }
                    }
                    if(all_rh){ ok=true; break; }
                }
            }
            if(ok) p2_d5++;
            else { p2_fail++; lock_guard<mutex> lk(mtx); still_open.push_back({fw3,fb3}); }
        }
    });
    for(auto& t:ts2) t.join();
    printf("=== PASS 2 FINAL: p2_rh=%zu p2_d5_rh=%zu | STILL_OPEN=%zu ===\n",
           p2_rh.load(), p2_d5.load(), p2_fail.load());
    for(size_t i=0;i<still_open.size()&&i<10;i++){
        auto [fw,fb]=still_open[i];
        printf("  HARD #%zu: W=[", i+1); for(int c=0;c<64;c++) if((fw>>c)&1ULL) printf("(%d,%d),",c/8,c%8);
        printf("] B=["); for(int c=0;c<64;c++) if((fb>>c)&1ULL) printf("(%d,%d),",c/8,c%8);
        printf("]\n");
    }
    return 0;
}
