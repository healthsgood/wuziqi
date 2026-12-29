
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <random>
#include <unordered_map>
#include <vector>
using namespace std;
static const int N = 7, CELLS = 49;
struct Line { uint64_t mask; };
vector<Line> build_live(uint64_t fw) {
    vector<Line> res;
    const int dr[4]={0,1,1,1}, dc[4]={1,0,1,-1};
    for(int r=0;r<N;r++) for(int c=0;c<N;c++) for(int d=0;d<4;d++){
        int r4=r+4*dr[d], c4=c+4*dc[d];
        if(r4<0||r4>=N||c4<0||c4>=N) continue;
        uint64_t m=0; for(int k=0;k<5;k++) m|=1ULL<<((r+k*dr[d])*N+(c+k*dc[d]));
        if(!(m & fw)) res.push_back({m});
    }
    return res;
}
struct MBSolver {
    int R_len; uint64_t nodes=0, limit=300000; bool timed_out=false;
    unordered_map<uint64_t,int8_t> memo;
    bool solve_bool(uint32_t bm, uint32_t mm, bool bturn, const vector<uint32_t>& cur) {
        if (++nodes > limit) { timed_out = true; return false; }
        vector<uint32_t> rem; rem.reserve(cur.size());
        for (uint32_t e : cur) { if (e & bm) continue; if ((e & ~mm) == 0) return false; rem.push_back(e); }
        if (rem.empty()) return true;
        uint32_t emp = ((1U << R_len) - 1U) & ~(bm | mm);
        if (!emp) return false;
        uint64_t key = ((uint64_t)bm << 25) | ((uint64_t)mm << 1) | (bturn ? 1ULL : 0ULL);
        auto it = memo.find(key); if (it != memo.end()) return it->second != 0;
        if (bturn) {
            uint32_t forced = 0;
            for (uint32_t e : rem) { uint32_t av = e & emp; if (!av) { memo[key]=0; return false; } if ((av&(av-1))==0) forced|=av; }
            if (forced) {
                if ((forced&(forced-1))!=0) { memo[key]=0; return false; }
                bool r = solve_bool(bm|forced, mm, false, rem); if(!timed_out) memo[key]=r?1:0; return r;
            }
            pair<int,int> cs[24]; int nc=0; uint32_t t=emp;
            while(t){ int idx=__builtin_ctz(t); uint32_t bit=1U<<idx; t^=bit; int h=0; for(uint32_t e:rem) if(e&bit) h++; if(h) cs[nc++]={h,idx}; }
            sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
            for(int i=0;i<nc;i++){ if(solve_bool(bm|(1U<<cs[i].second),mm,false,rem)){ memo[key]=1; return true; } if(timed_out) return false; }
            memo[key]=0; return false;
        } else {
            if (!solve_bool(bm, mm, true, rem)) { if(!timed_out) memo[key]=0; return false; }
            uint32_t t = emp;
            while(t){ int idx=__builtin_ctz(t); uint32_t bit=1U<<idx; t^=bit;
                vector<uint32_t> nxt; nxt.reserve(rem.size()); for(uint32_t e:rem) nxt.push_back(e & ~bit);
                if(!solve_bool(bm,mm|bit,true,nxt)){ if(!timed_out) memo[key]=0; return false; }
            }
            memo[key]=1; return true;
        }
    }
    uint64_t count_tree(uint32_t bm, uint32_t mm, bool bturn, const vector<uint32_t>& cur, uint64_t cap) {
        vector<uint32_t> rem;
        for (uint32_t e : cur) { if (e & bm) continue; if ((e & ~mm) == 0) return cap+1; rem.push_back(e); }
        if (rem.empty()) return 1;
        uint32_t emp = ((1U << R_len) - 1U) & ~(bm | mm);
        if (!emp) return cap+1;
        if (bturn) {
            uint32_t forced = 0;
            for (uint32_t e : rem) { uint32_t av = e & emp; if (!av) return cap+1; if ((av&(av-1))==0) forced|=av; }
            if (forced) { if ((forced&(forced-1))!=0) return cap+1; return 1 + count_tree(bm|forced, mm, false, rem, cap); }
            pair<int,int> cs[24]; int nc=0; uint32_t t=emp;
            while(t){ int idx=__builtin_ctz(t); uint32_t bit=1U<<idx; t^=bit; int h=0; for(uint32_t e:rem) if(e&bit) h++; if(h) cs[nc++]={h,idx}; }
            sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
            for(int i=0;i<nc;i++){
                int idx=cs[i].second;
                uint64_t k2=((uint64_t)(bm|(1U<<idx))<<25)|((uint64_t)mm<<1)|0ULL;
                auto it=memo.find(k2); if(it!=memo.end() && it->second==0) continue;
                uint64_t c = count_tree(bm|(1U<<idx), mm, false, rem, cap);
                if (c <= cap) return 1 + c;
            }
            return cap+1;
        } else {
            uint64_t tot = 1 + count_tree(bm, mm, true, rem, cap);
            if (tot > cap) return cap+1;
            uint32_t t = emp;
            while(t){ int idx=__builtin_ctz(t); uint32_t bit=1U<<idx; t^=bit;
                vector<uint32_t> nxt; for(uint32_t e:rem) nxt.push_back(e & ~bit);
                tot += count_tree(bm, mm|bit, true, nxt, cap - tot);
                if (tot > cap) return cap+1;
            }
            return tot;
        }
    }
};
bool find_outer_pairing(const vector<Line>& live, uint64_t R_mask, uint64_t occ, int t_thresh,
                        int node_lim, vector<pair<int,int>>& out_ps) {
    uint64_t need[64]; int nn = 0;
    for (auto& ln : live) {
        if (__builtin_popcountll(ln.mask & R_mask) < t_thresh) {
            uint64_t out = ln.mask & ~R_mask & ~occ;
            if (__builtin_popcountll(out) < 2) return false;
            need[nn++] = out;
        }
    }
    if (nn == 0) { out_ps.clear(); return true; }
    uint64_t cl[49] = {0};
    for (int i = 0; i < nn; i++) { uint64_t t = need[i]; while(t){ int c=__builtin_ctzll(t); t&=t-1; cl[c]|=1ULL<<i; } }
    uint64_t allu = (nn == 64) ? ~0ULL : ((1ULL << nn) - 1ULL);
    uint64_t avail = ((1ULL << CELLS) - 1ULL) & ~R_mask & ~occ;
    int nodes = 0; pair<int,int> stk[25]; int depth = 0;
    auto dfs = [&](auto& self, uint64_t u, uint64_t av) -> bool {
        if (!u) { out_ps.assign(stk, stk + depth); return true; }
        if (++nodes > node_lim) return false;
        int bn=100; uint64_t bm=0; uint64_t t=u;
        while(t){ int i=__builtin_ctzll(t); t&=t-1; uint64_t r=need[i]&av; int c=__builtin_popcountll(r); if(c<2) return false; if(c<bn){bn=c;bm=r;if(c==2)break;} }
        int ac[5], na=0; while(bm){ ac[na++]=__builtin_ctzll(bm); bm&=bm-1; }
        struct Opt{int u,v; uint64_t h; int cnt;} o[10]; int no=0;
        for(int i=0;i<na;i++) for(int j=i+1;j<na;j++){ uint64_t h=cl[ac[i]]&cl[ac[j]]&u; o[no++]={ac[i],ac[j],h,__builtin_popcountll(h)}; }
        sort(o,o+no,[](auto&a,auto&b){return a.cnt>b.cnt;});
        for(int k=0;k<no;k++){ uint64_t bit=(1ULL<<o[k].u)|(1ULL<<o[k].v); stk[depth++]={o[k].u,o[k].v}; if(self(self,u&~o[k].h,av&~bit)) return true; depth--; if(nodes>node_lim) return false; }
        return false;
    };
    return dfs(dfs, allu, avail);
}
int sa_cost(const vector<Line>& live, uint64_t R, uint64_t occ, int t) {
    int c=0; for(auto& ln:live){ int h=__builtin_popcountll(ln.mask&R); if(h<t){ c+=10+(t-h)*4; if(__builtin_popcountll(ln.mask&~R&~occ)<2) c+=1000; } } return c;
}
void probe(int r0, int c0, int m) {
    int b0=r0*N+c0, w0=(r0==3&&c0==3)?(3*N+2):(3*N+3);
    uint64_t fb=1ULL<<b0, fw=1ULL<<w0, occ=fb|fw;
    auto live=build_live(fw);
    vector<int> pool; for(int i=0;i<CELLS;i++) if(!((occ>>i)&1ULL)) pool.push_back(i);
    mt19937_64 rng(0x1234ULL ^ (r0*41+c0*13+m*7));
    int oh=0, mbo=0, min_need=999, best_e=999; uint64_t best_tree=999999999;
    auto tend = chrono::steady_clock::now() + chrono::seconds(2);
    while (chrono::steady_clock::now() < tend) {
        vector<int> perm=pool; shuffle(perm.begin(),perm.end(),rng);
        uint64_t R=0; vector<int> inR(perm.begin(),perm.begin()+m), outR(perm.begin()+m,perm.end());
        for(int c:inR) R|=1ULL<<c;
        int cur=sa_cost(live,R,occ,3); double temp=12.0;
        for(int step=0;step<2500 && chrono::steady_clock::now()<tend;step++){
            int i1=rng()%m, i2=rng()%outR.size();
            uint64_t R2=(R^(1ULL<<inR[i1]))|(1ULL<<outR[i2]);
            int c2=sa_cost(live,R2,occ,3); int d=c2-cur;
            if(d<=0 || exp(-d/temp)>(rng()/(double)rng.max())){ R=R2; cur=c2; swap(inR[i1],outR[i2]); }
            temp*=0.998;
            if(step%40==0){
                int nc=0; bool bad=false;
                for(auto& ln:live) if(__builtin_popcountll(ln.mask&R)<3){ nc++; if(__builtin_popcountll(ln.mask&~R&~occ)<2){bad=true;break;} }
                if(!bad && nc<min_need) min_need=nc;
                if(!bad){
                    vector<pair<int,int>> ps;
                    if(find_outer_pairing(live,R,occ,3,15000,ps)){
                        oh++;
                        int idx_of[49]; memset(idx_of,-1,sizeof(idx_of)); int k=0;
                        for(int c=0;c<CELLS;c++) if((R>>c)&1ULL) idx_of[c]=k++;
                        vector<uint32_t> edges;
                        for(auto& ln:live){
                            bool cov=false; for(auto& pr:ps) if((ln.mask&(1ULL<<pr.first))&&(ln.mask&(1ULL<<pr.second))){cov=true;break;}
                            if(cov) continue;
                            uint32_t e=0; uint64_t q=ln.mask&R; while(q){int c=__builtin_ctzll(q);q&=q-1;e|=1U<<idx_of[c];}
                            if(find(edges.begin(),edges.end(),e)==edges.end()) edges.push_back(e);
                        }
                        if((int)edges.size()<best_e) best_e=(int)edges.size();
                        MBSolver mb; mb.R_len=m; mb.limit=100000;
                        if(edges.empty() || mb.solve_bool(0,0,false,edges)){
                            mbo++;
                            uint64_t tr = edges.empty() ? 1 : mb.count_tree(0,0,false,edges,1000000);
                            if(tr<best_tree) best_tree=tr;
                        }
                    }
                }
            }
        }
    }
    printf("(%d,%d) m=%2d: min_need=%2d outer=%4d best_e=%2d mb_ok=%3d best_tree=%llu\n",
           r0,c0,m,min_need,oh,best_e,mbo,(unsigned long long)best_tree);
    fflush(stdout);
}
int main(){
    probe(0,0,10); probe(0,0,12); probe(0,0,14);
    probe(3,3,10); probe(3,3,12); probe(3,3,14);
    probe(2,2,12); probe(3,2,12);
    return 0;
}
