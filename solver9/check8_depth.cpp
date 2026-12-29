
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
using namespace std;
static const int N = 8, NL = 96;
static uint64_t L_MASK[NL];
static uint8_t L_DIR[NL];
static int C_LINES[64][20], C_NLINES[64];
static void build_lines(){
    memset(C_NLINES,0,sizeof(C_NLINES)); int nl=0;
    const int dr[4]={0,1,1,1}, dc[4]={1,0,1,-1};
    for(int r=0;r<N;r++) for(int c=0;c<N;c++) for(int d=0;d<4;d++){
        int er=r+4*dr[d], ec=c+4*dc[d]; if(er<0||er>=N||ec<0||ec>=N) continue;
        uint64_t m=0; for(int k=0;k<5;k++){ int idx=(r+k*dr[d])*N+(c+k*dc[d]); m|=1ULL<<idx; C_LINES[idx][C_NLINES[idx]++]=nl; }
        L_DIR[nl]=d; L_MASK[nl++]=m;
    }
}
static inline int es_eval(uint64_t opp, uint64_t def, int deg[64], int& f1, int& nf){
    memset(deg,0,sizeof(int)*64); f1=-1; nf=0; int s=0;
    for(int i=0;i<NL;i++){
        if(L_MASK[i]&def) continue;
        uint64_t hits=L_MASK[i]&opp; int m=__builtin_popcountll(hits);
        if(m==5){ nf=9; return 10000; }
        if(m==4){ int emp=__builtin_ctzll(L_MASK[i]&~opp); if(f1==-1){f1=emp;nf=1;} else if(f1!=emp) nf=2; }
        int w=1<<m; s+=w;
        uint64_t rem=L_MASK[i]&~opp; while(rem){ int c=__builtin_ctzll(rem); rem&=rem-1; deg[c]+=w; }
    }
    return s;
}
static bool has_pair(uint64_t opp, uint64_t def, int lim){
    uint64_t lm[NL]; int nl=0;
    for(int i=0;i<NL;i++){
        if(L_MASK[i]&def) continue;
        uint64_t rem=L_MASK[i]&~opp;
        if(__builtin_popcountll(rem)<2) return false;
        lm[nl++]=rem;
    }
    if(nl==0) return true;
    uint64_t clo[64]={0}, chi[64]={0};
    for(int i=0;i<nl;i++){ uint64_t r=lm[i]; while(r){ int c=__builtin_ctzll(r); r&=r-1; if(i<64) clo[c]|=1ULL<<i; else chi[c]|=1ULL<<(i-64); } }
    uint64_t alo=(nl>=64)?~0ULL:((1ULL<<nl)-1ULL);
    uint64_t ahi=(nl<=64)?0ULL:((1ULL<<(nl-64))-1ULL);
    uint64_t av=~(opp|def); int nd=0;
    auto dfs=[&](auto& self, uint64_t ulo, uint64_t uhi, uint64_t a)->bool{
        if((ulo|uhi)==0) return true;
        if(++nd>lim) return false;
        int bn=100; uint64_t bm=0;
        uint64_t t=ulo; while(t){ int i=__builtin_ctzll(t); t&=t-1; uint64_t rem=lm[i]&a; int cnt=__builtin_popcountll(rem); if(cnt<2) return false; if(cnt<bn){bn=cnt;bm=rem;if(cnt==2)break;} }
        if(bn>2){ t=uhi; while(t){ int i=64+__builtin_ctzll(t); t&=t-1; uint64_t rem=lm[i]&a; int cnt=__builtin_popcountll(rem); if(cnt<2) return false; if(cnt<bn){bn=cnt;bm=rem;if(cnt==2)break;} } }
        int ac[5], na=0; while(bm){ ac[na++]=__builtin_ctzll(bm); bm&=bm-1; }
        struct Opt{int u,v; uint64_t hl,hh; int cnt;} o[10]; int no=0;
        for(int i=0;i<na;i++) for(int j=i+1;j<na;j++){
            uint64_t hl=clo[ac[i]]&clo[ac[j]]&ulo, hh=chi[ac[i]]&chi[ac[j]]&uhi;
            o[no++]={ac[i],ac[j],hl,hh,__builtin_popcountll(hl)+__builtin_popcountll(hh)};
        }
        sort(o,o+no,[](auto&x,auto&y){return x.cnt>y.cnt;});
        for(int k=0;k<no;k++){ uint64_t b=(1ULL<<o[k].u)|(1ULL<<o[k].v); if(self(self,ulo&~o[k].hl,uhi&~o[k].hh,a&~b)) return true; if(nd>lim) return false; }
        return false;
    };
    return dfs(dfs,alo,ahi,av);
}
// Count minimum number of greedy ES moves by White (against worst/greedy Black replies) until static pairing holds!
int main(){
    build_lines();
    uint64_t opp0 = (1ULL<<0);
    uint64_t def0 = (1ULL<<(3*8+3));
    printf("8x8 (0,0) vs (3,3) — greedy alternating play checking static pairing & ES:\n");
    uint64_t opp=opp0, def=def0;
    for(int ply=2; ply<=20; ply++){
        int deg[64], f1, nf;
        int s = es_eval(opp, def, deg, f1, nf);
        bool pk = has_pair(opp, def, 200000);
        int live=0; for(int i=0;i<NL;i++) if(!(L_MASK[i]&def)) live++;
        printf("  ply=%2d (B=%d W=%d): ES=%3d live=%2d pairing=%s\n",
               ply, __builtin_popcountll(opp), __builtin_popcountll(def), s, live, pk?"YES!":"no");
        if(pk) break;
        if(ply%2==0){ // Black plays max ES increase
            int bm=-1, bs=-1;
            for(int c=0;c<64;c++) if(!((opp|def)&(1ULL<<c)) && deg[c]>bs){ bs=deg[c]; bm=c; }
            opp |= 1ULL<<bm;
        } else { // White plays max ES decrease (or block 4)
            int wm = (nf==1) ? f1 : -1;
            if(wm<0){ int bs=-1; for(int c=0;c<64;c++) if(!((opp|def)&(1ULL<<c)) && deg[c]>bs){ bs=deg[c]; wm=c; } }
            def |= 1ULL<<wm;
        }
    }
    return 0;
}
