// Exact test on 8x8 1.B(0,0) with W4_SYM2 = [(3,3),(4,4),(4,5)]:
// 1. Try ALL 64 White #4 moves for pure static pairing (node_lim=12000)
// 2. For ANY still-open state, measure if 1 extra round (White #5) closes 100% of its Black replies
//    AND measure if ResHyper (|R| <= 16) closes it RIGHT AT White #4!
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <thread>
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
uint64_t canon_diag(uint64_t m) {
    uint64_t r = 0; while (m) { int i=__builtin_ctzll(m); m&=m-1; r|=1ULL<<((i%8)*8+(i/8)); } return r;
}
struct PairHash { size_t operator()(const pair<uint64_t,uint64_t>& p) const { uint64_t h=p.first*0x9e3779b97f4a7c15ULL; h^=p.second+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2); return h; } };
int pick_anchor(uint64_t fw, uint64_t fb, const vector<int>& plan) {
    uint64_t occ = fw | fb;
    for (uint64_t L : ALL_LINES) if (!(L & fw) && __builtin_popcountll(L & fb) >= 4) {
        uint64_t e = L & ~occ; if (e) return __builtin_ctzll(e);
    }
    for (int a : plan) if (!((occ >> a) & 1ULL)) return a;
    int bc=-1, bs=-1;
    for (int c=0;c<CELLS;c++) if (!((occ>>c)&1ULL)) {
        int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw)&&(L&(1ULL<<c))) s += 1 + 10*__builtin_popcountll(L&fb);
        if (s>bs) { bs=s; bc=c; }
    }
    return bc;
}
int main() {
    init_lines();
    vector<int> pl = {3*8+3, 4*8+4, 4*8+5, 5*8+4, 1*8+4, 4*8+3};
    unordered_set<pair<uint64_t,uint64_t>, PairHash> cur;
    cur.insert({0ULL, 1ULL});
    for (int rd = 1; rd <= 3; rd++) {
        unordered_set<pair<uint64_t,uint64_t>, PairHash> nxt;
        for (auto& [fw, fb] : cur) {
            int w = pick_anchor(fw, fb, pl);
            uint64_t fw2 = fw | (1ULL << w), occ = fw2 | fb;
            for (int b = 0; b < CELLS; b++) if (!((occ >> b) & 1ULL)) {
                uint64_t fb2 = fb | (1ULL << b);
                uint64_t dfw = canon_diag(fw2), dfb = canon_diag(fb2);
                nxt.insert((make_pair(dfw,dfb)<make_pair(fw2,fb2))?make_pair(dfw,dfb):make_pair(fw2,fb2));
            }
        }
        cur = std::move(nxt);
    }
    vector<pair<uint64_t,uint64_t>> vec(cur.begin(), cur.end());
    atomic<size_t> c_sp{0}, idx{0};
    vector<uint8_t> is_open(vec.size(), 0);
    vector<thread> ts;
    for (int t = 0; t < 16; t++) ts.emplace_back([&](){
        while (true) {
            size_t i = idx.fetch_add(1);
            if (i >= vec.size()) break;
            auto [fw, fb] = vec[i];
            uint64_t occ = fw | fb;
            bool ok = false;
            pair<int,int> cs[64]; int nc=0;
            for (int c=0;c<CELLS;c++) if (!((occ>>c)&1ULL)) {
                int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw)&&(L&(1ULL<<c))) s += 1 + 12*__builtin_popcountll(L&fb);
                cs[nc++]={s,c};
            }
            sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
            // Try ALL remaining empty cells!
            for (int k=0;k<nc && !ok;k++) {
                if (find_sp(fw | (1ULL << cs[k].second), fb, 10000)) ok = true;
            }
            if (ok) c_sp++; else is_open[i] = 1;
        }
    });
    for (auto& t : ts) t.join();
    vector<pair<uint64_t,uint64_t>> rem;
    for (size_t i = 0; i < vec.size(); i++) if (is_open[i]) rem.push_back(vec[i]);
    printf("FULL White #4 (all 64 moves, nl=10000): %zu / %zu (%.2f%%) CLOSED! %zu remain!\n",
           c_sp.load(), vec.size(), 100.0*c_sp.load()/vec.size(), rem.size());
    // Inspect first 5 remaining! Also count how many have a Black 3-in-a-row threat!
    int has3=0, has4=0, w4_3w=0;
    for (auto& [fw, fb] : rem) {
        if (__builtin_popcountll(fw) != 3) w4_3w++;
        int mx=0; for(uint64_t L:ALL_LINES) if(!(L&fw)) mx=max(mx,__builtin_popcountll(L&fb));
        if(mx>=3) has3++; if(mx>=4) has4++;
    }
    printf("  Among %zu open: has_b3=%d has_b4=%d non_3W=%d\n", rem.size(), has3, has4, w4_3w);
    // Test: on first 100 remaining open states, pick best White #4 and check if ALL 56 Black replies hit White #5 static pairing!
    int s_tot = min((int)rem.size(), 50), s_ok = 0, s_fail_replies = 0;
    for (int i = 0; i < s_tot; i++) {
        auto [fw, fb] = rem[i]; uint64_t occ = fw | fb;
        // Try top 10 White #4 candidates (highest threat block + line kill)
        pair<int,int> cs[64]; int nc=0;
        for (int c=0;c<CELLS;c++) if(!((occ>>c)&1ULL)) {
            int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw)&&(L&(1ULL<<c))) s += 1 + 15*__builtin_popcountll(L&fb);
            cs[nc++]={s,c};
        }
        sort(cs,cs+nc,[](auto&a,auto&b){return a.first>b.first;});
        bool closed = false;
        for (int k=0;k<8 && k<nc && !closed;k++) {
            uint64_t fw4 = fw | (1ULL << cs[k].second);
            uint64_t occ4 = fw4 | fb;
            bool all_b = true;
            for (int b=0;b<CELLS;b++) if(!((occ4>>b)&1ULL)) {
                uint64_t fb4 = fb | (1ULL<<b);
                if (has_five(fb4)) { all_b = false; break; }
                uint64_t occ5 = fw4 | fb4;
                bool w5ok = false;
                // Check urgent block first!
                int blk = -1;
                for (uint64_t L:ALL_LINES) if(!(L&fw4)&&__builtin_popcountll(L&fb4)>=4){uint64_t e=L&~occ5; if(e){blk=__builtin_ctzll(e);break;}}
                if (blk >= 0) { if (find_sp(fw4|(1ULL<<blk), fb4, 3000)) w5ok = true; }
                else {
                    pair<int,int> c5[64]; int n5=0;
                    for(int w5=0;w5<CELLS;w5++) if(!((occ5>>w5)&1ULL)){
                        int s=0; for(uint64_t L:ALL_LINES) if(!(L&fw4)&&(L&(1ULL<<w5))) s+=1+15*__builtin_popcountll(L&fb4);
                        c5[n5++]={s,w5};
                    }
                    sort(c5,c5+n5,[](auto&a,auto&b){return a.first>b.first;});
                    for(int j=0;j<10 && j<n5 && !w5ok;j++) if(find_sp(fw4|(1ULL<<c5[j].second), fb4, 2500)) w5ok=true;
                }
                if (!w5ok) { all_b = false; break; }
            }
            if (all_b) closed = true;
        }
        if (closed) s_ok++; else s_fail_replies++;
    }
    printf("  Sample 1-more-round (White #5 pure static pairing) on %d open states: %d/%d CLOSED!\n", s_tot, s_ok, s_tot);
    return 0;
}
