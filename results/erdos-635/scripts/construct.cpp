#include <cstdio>
#include <cstdlib>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <cassert>
#include <cstdint>
#include <algorithm>
#include <vector>
using namespace std;
struct Bin {int x,y;};
struct Node {int v,parent,t;};
vector<Bin> bins;
vector<unsigned short> sp;
vector<Node> bfs;
int N,limit; bool emitlog=false;
long long changes;
int maxDepth,maxWidth;
int odd(int v){return v>>__builtin_ctz(v);}
bool clash(int v,int w){return w && v!=w && v%abs(v-w)==0;}
bool edge(int v,int t){
 int d=abs(v-t);
 return v>0 && !(v%2) && v<=N && t>0 && t%2 && t<=N && d>=3 && v%d==0;
}
// Transaction verifier. Save the original contents once per modified bin,
// including bins visited by a search branch that is later undone.
struct Edit {int t; Bin before;};
vector<Edit> original;
vector<int> expected,actual;
void touch(int t){
 assert(t>=1 && t<=N && t%2);
 for(auto e:original)if(e.t==t)return;
 original.push_back({t,bins[t/2]});
}
void verify(){
 expected.clear(); actual.clear(); expected.push_back(N);
 for(auto e:original){
  int t=e.t;
  for(int v:{e.before.x,e.before.y})if(v)expected.push_back(v);
  auto [a,b]=bins[t/2];
  for(int v:{a,b})if(v){
   int delta=abs(t-v);
   assert(v>=6 && v<=N && v%2==0 && (v&(v-1))!=0);
   assert(delta>=3 && t%delta==0);
   actual.push_back(v);
  }
  if(a&&b)assert(abs(a-b)>=2 && max(a,b)%abs(a-b)==0);
 }
 sort(expected.begin(),expected.end());sort(actual.begin(),actual.end());
 assert(expected==actual);
 if(emitlog){int h[2]={N,(int)original.size()};fwrite(h,4,2,stdout);for(auto e:original){int r[3]={e.t,bins[e.t/2].x,bins[e.t/2].y};fwrite(r,4,3,stdout);}}
 original.clear();
}
void put(int t,int v,int out){
 touch(t);
 Bin &b=bins[t/2];
 if(b.x==out)b.x=v;
 else {assert(b.y==out);b.y=v;}
 assert(edge(v,t) && (!b.x || !b.y || clash(b.x,b.y)));
 changes++;
}
// Search for a path along which each insertion displaces at most one occupant.
bool consider(int i,int t,bool expand){
 if(t>N)return false;
 int v=bfs[i].v;
 auto [x,y]=bins[t/2];
 if(x==v||y==v)return false;
 if(expand)for(int j=i;j>0;j=bfs[j].parent)if(bfs[j].t==t)return false;
 bool a=x&&!clash(x,v),b=y&&!clash(y,v);
 if(!a&&!b&&(!x||!y)){
  int depth=0;
  put(t,v,0);
  while(i>0){
   auto [w,j,s]=bfs[i];
   put(s,bfs[j].v,w);
   i=j;depth++;
  }
  maxDepth=max(depth,maxDepth);
  return true;
 }
 if(expand&&!(a&&b)){
  for(int w:{x,y})if(w && (w==x?!b:!a)){
   bool seen=false;
   for(auto n:bfs)if(n.v==w){seen=true;break;}
   if(!seen)bfs.push_back({w,i,t});
  }
 }
 return false;
}
int trail[100],budget,repairs=0,maxRepair=0;
vector<Edit> edits;
// Fallback: bounded search allowing two displacements. Undo failed branches.
bool repair(int v,int depth,int left){
 if(!left||--budget<0)return false;
 int m=odd(v);
 vector<int> opts;
 for(int d=1;d*d<=m;d+=2)if(m%d==0){
  opts.push_back(m/d);
  if(d!=1 && d*d!=m)opts.push_back(d);
 }
 for(int num=0;num<=2;num++)for(int d:opts)for(int t:{v-d,v+d}){
  if(t>N||find(trail,trail+depth,t)!=trail+depth)continue;
  Bin &b=bins[t/2];
  auto [x,y]=b;
  bool a=x&&!clash(x,v),c=y&&!clash(y,v);
  if(x&&y&&!a&&!c)a=true;
  if(num!=a+c)continue;
  int old=edits.size();
  touch(t);
  edits.push_back({t,b});trail[depth]=t;
  if(a)b.x=0;
  if(c)b.y=0;
  put(t,v,0);
  if((!a||repair(x,depth+1,left-1))&&(!c||repair(y,depth+1,left-1)))return true;
  while((int)edits.size()>old){
   auto [s,h]=edits.back();touch(s);bins[s/2]=h;edits.pop_back();
  }
  if(budget<0)return false;
 }
 return false;
}
bool insert(){
 bfs.clear();bfs.push_back({N,-1,0});
 for(int i=0;i<(int)bfs.size();i++){
  int v=bfs[i].v,m=odd(v);
  int divs[2048],k=1;divs[0]=1;
  for(int u=m;u>1;){
   int p=sp[u/2]?sp[u/2]:u,h=k;
   do {
    u/=p;
    for(int j=0;j<h;j++){assert(k<2048);divs[k]=divs[k-h]*p;k++;}
   }while(u%p==0);
  }
  for(bool expand:{false,true}){
   for(int j=k-1;j>0;j--){
    int d=divs[j];
    if(consider(i,v-d,expand)||consider(i,v+d,expand))return true;
   }
  }
 }
 repairs++;
 edits.clear();
 for(int depth=2;depth<20;depth++){
  budget=10000;
  if(repair(N,0,depth)){maxRepair=max(maxRepair,depth);return true;}
 }
 return false;
}
int main(int argc,char**argv){
 limit=atoi(argv[1]);emitlog=argc>2;assert(limit>=2&&limit<=160000000);
 bins.resize(limit/2+1);sp.resize(limit/2+1);
 for(int p=3;p*p<=limit;p+=2)if(!sp[p/2])
  for(int j=p*p;j<=limit;j+=2*p)if(!sp[j/2])sp[j/2]=p;
 for(N=6;N<=limit;N+=2){
  if(!(N&(N-1)))continue;
  if(!insert()){
   printf("stuck %d size %zu\n",N,bfs.size());
   for(auto n:bfs)printf("%d ",n.v);
   puts("");return 1;
  }
  verify();
  maxWidth=max(maxWidth,(int)bfs.size());
 }
 // Final direct coverage audit independent of the edit history.
 vector<bool> seen(limit/2+1);
 for(auto b:bins)for(int v:{b.x,b.y})if(v){
  assert(v>=2 && v<=limit && v%2==0 && !seen[v/2]);seen[v/2]=true;
 }
 for(int v=2;v<=limit;v+=2)assert(seen[v/2]==bool(v&(v-1)));
 fprintf(stderr,"repairs %d maxRepair %d\n",repairs,maxRepair);
 fprintf(stderr,"through %d depth %d width %d changes %lld\n",limit,maxDepth,maxWidth,changes);
}
