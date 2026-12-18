// Independent checker. Reads the stream written by `construct LIMIT log` and shares no code with it.
// For every even N it confirms that each even non-power of two y <= N sits in exactly one slot of an odd
// t <= N with |y-t| >= 3 dividing y, and that two numbers sharing a t conflict.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <numeric>
using std::vector;
static void die(const char*m,long n){fprintf(stderr,"FAILED at N=%ld: %s\n",n,m);exit(1);}
int main(int c,char**v){
  long limit=atol(v[1]),done=0,moved=0;
  vector<std::array<int,2>> slot(limit/2+1,{0,0}); vector<int> home(limit/2+1,0);   // home[y/2] = t
  int h[2],r[3]; vector<int> old,ts;
  for(long N=6;N<=limit;N+=2){
    if((N&(N-1))==0)continue;
    if(fread(h,4,2,stdin)!=2||h[0]!=N)die("missing record",N);
    old.clear();ts.clear();
    for(int i=0;i<h[1];i++){
      if(fread(r,4,3,stdin)!=3)die("short record",N);
      long t=r[0]; if(t<1||t>N||t%2==0)die("bad target",N);
      for(int y:slot[t/2])if(y){old.push_back(y);home[y/2]=0;}
      slot[t/2]={r[1],r[2]};ts.push_back(t);
    }
    old.push_back(N);
    for(long t:ts){
      auto s=slot[t/2];
      for(long y:s)if(y){
        long d=labs(y-t);
        if(y<2||y>N||y%2||d<3||y%d)die("illegal pair",N);
        if(home[y/2])die("number placed twice",N);
        home[y/2]=t;
      }
      if(s[0]&&s[1]){long a=s[0],b=s[1],d=labs(a-b);if(d<2||a%d)die("no conflict",N);}
    }
    size_t in=0;for(long t:ts)for(int y:slot[t/2])in+=y!=0;
    if(in!=old.size())die("count changed",N);
    for(int y:old)if(!home[y/2])die("number lost",N);
    done++;moved+=old.size()-1;
  }
  printf("every N up to %ld checked: %ld numbers placed, %ld moves\n",limit,done,moved);
}
