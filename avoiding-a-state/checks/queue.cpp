// Forward rows on m local sites and one port. Replace the port by a line of L sites.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
constexpr int M=12,N=23, K=3;
int m,L,n,k;
struct Machine{int a[K][M+1]{};};
using MASK=uint32_t;
struct Stats{int aa,cc,best,ax,cx,port;bool sc,sync;};
string row(Machine const&A){
 string z;
 for(int i=0;i<k;i++){
   if(i)z+=",";
   for(int j=0;j<=m;j++)z+="0123456789abc"[A.a[i][j]];
 }
 return z;
}
struct Runner{
 int vis[1<<N]{},id=0;MASK levels[1<<N];int queue[1<<N];
 MASK dx[K][1<<(M+1)]{};
 int go[K][N]{};
 int pairDist[N*N],head[N*N],stk[N*N],edge[K*N*N],nxt[K*N*N],first[N];
 bool connected(const Machine&A){
   MASK out[M+1]={},in[M+1]={};
   for(int c=0;c<k;c++)for(int i=0;i<=m;i++){
     out[i]|=1u<<A.a[c][i];in[A.a[c][i]]|=1u<<i;
   }
   auto all=[&](MASK *e){
     MASK v=1,add=1;
     while(add){
       int i=__builtin_ctz(add);add&=add-1;
       add|=e[i]&~v;v|=e[i];
     }
     return v+1==(1u<<(m+1));
   };
   return all(out)&&all(in);
 }
 void graph(const Machine&A){
   for(int c=0;c<k;c++){
     for(int i=0;i<m;i++)go[c][i]=A.a[c][i];
     for(int i=m;i+1<n;i++)go[c][i]=i+1;
     go[c][n-1]=A.a[c][m];
   }
   fill(head,head+n*n,-1);int e=0;
   for(int c=0;c<k;c++)for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
     int x=go[c][i],y=go[c][j];
     int v=x==y?0:min(x,y)*n+max(x,y);
     edge[e]=i*n+j;nxt[e]=head[v];head[v]=e++;
   }
 }
 bool bfs(){
   fill(pairDist,pairDist+n*n,-1);fill(first,first+n,n*n);
   pairDist[0]=0;stk[0]=0;int size=1;
   for(int i=0;i<size;i++){
     int y=stk[i];
     for(int e=head[y];e!=-1;e=nxt[e]){
       int z=edge[e];
       if(pairDist[z]!=-1)continue;
       pairDist[z]=pairDist[y]+1;
       first[z/n]=min(first[z/n],pairDist[z]);first[z%n]=min(first[z%n],pairDist[z]);
       stk[size++]=z;
     }
   }
   return size==1+n*(n-1)/2;
 }
 void local(){
   for(int c=0;c<k;c++){
     MASK rev[M+1]={};
     for(int j=0;j<=m;j++)rev[go[c][j==m?n-1:j]]|=1u<<(j==m?n-1:j);
     for(MASK x=1;x<1u<<(m+1);x++)dx[c][x]=dx[c][x&(x-1)]|rev[__builtin_ctz(x)];
   }
 }
 // A strict cap on the query cost is optional. Return limit+1 if the bound is exceeded.
 int avoid(int p,int limit=N*N){
   if(++id==2000000000){memset(vis,0,sizeof(vis));id=1;}
   MASK start=1u<<p, mask=(1u<<(m+1))-1;int size=1;
   vis[start]=id;queue[0]=start;levels[start]=0;
   for(int i=0;i<size;i++){
     MASK S=queue[i];int d=levels[S]+1;if(d>limit)return d;
     MASK base=(S&~mask)>>1;
     for(int c=0;c<k;c++){
       MASK T=base|dx[c][S&mask];if(!T)return d;
       if(vis[T]!=id){queue[size++]=T;vis[T]=id;levels[T]=d;}
     }
   }
   return 0;
 }
 Stats run(Machine const&A, bool allow=false){
   Stats r{};if(!connected(A))return r;r.sc=true;
   graph(A);r.sync=bfs();if(!r.sync&&!allow)return r;
   local();
   int port=0;
   for(int p=0;p<=m;p++){
     int t=avoid(p);if(p==m)port=t;
     if(t>r.aa){r.aa=t;r.ax=p;}
     if(first[p]<n*n)r.best=max(r.best,min(t,first[p]));
   }
   r.port=port;
   if(port&&port+L-1>r.aa){r.aa=port+L-1;r.ax=n-1;}
   for(int p=0;p<n;p++){
     if(first[p]<n*n&&first[p]>r.cc){r.cc=first[p];r.cx=p;}
     if(p>m&&first[p]<n*n&&port)r.best=max(r.best,min(port+p-m,first[p]));
   }
   return r;
 }
} r;
long long tried,scCount,good;int am,cm,mm,pm,totalA,totalC;
string Aw,Cw,Mw,Pw;
void record(Machine const&A,Stats s){
  tried++;
  if(s.sc)scCount++;
  if(!s.sync)return;
  good++;
  if(s.aa>am){Aw=row(A)+" at "+to_string(s.ax);am=s.aa;}
  if(s.cc>cm){Cw=row(A)+" at "+to_string(s.cx);cm=s.cc;}
  if(s.best>mm){Mw=row(A);mm=s.best;}
  if(s.port>pm){Pw=row(A);pm=s.port;}
  if(s.aa>=2*n-2){
    if(s.aa>2*n-2||++totalA<=3)cout<<"highA "<<n<<' '<<row(A)<<" avoid "<<s.aa<<" at "<<s.ax<<endl;
    if(s.aa>2*n-2)exit(11);
  }
  if(3*s.cc>4*n&&++totalC<=3)cout<<"highC "<<n<<' '<<row(A)<<" merge "<<s.cc<<" at "<<s.cx<<endl;
}
void exhaustive(){
   assert(m<=4&&k==2);
   Machine x;int q=1;for(int j=0;j<=m;j++)q*=m+1;
   auto set=[&](int a,int j){for(int i=0;i<=m;i++){x.a[a][i]=j%(m+1);j/=(m+1);}};
   for(int i=0;i<q;i++){
     set(0,i);
     for(int j=0;j<i;j++){set(1,j);record(x,r.run(x));}
   }
}
mt19937 gen(112);
int rnd(int z){return gen()%z;}
void search(int reps){
  for(int attempt=0;attempt<reps;attempt++){
    Machine x;Stats s{};int mode=attempt%8;
    auto score=[&](Stats z){
      if(mode<3)return z.aa+0.03*z.cc;
      if(mode<5)return z.cc+0.03*z.aa;
      if(mode==5)return z.best+0.03*z.cc;
      return z.port+0.02*z.aa;
    };
    while(!s.sync){
      for(int j=0;j<k;j++){
        iota(x.a[j],x.a[j]+m+1,0);shuffle(x.a[j],x.a[j]+m+1,gen);
        if(j||rnd(4)==1)for(int z=rnd(m/2+1)+1;z>0;z--)x.a[j][rnd(m+1)]=rnd(m+1);
      }
      s=r.run(x);
      record(x,s);
    }
    for(int j=0;j<480;j++){
      Machine y=x;int b=rnd(k),i=rnd(m+1),t=rnd(m+1);
      if(rnd(2))swap(y.a[b][i],y.a[b][t]);else y.a[b][i]=t;
      Stats v=r.run(y);
      record(y,v);if(!v.sync)continue;
      double rate=0.06+0.61*(1-j/480.);
      if(score(v)>=score(s)||rnd(10000000)<10000000*exp((score(v)-score(s))/rate)){x=y;s=v;}
    }
  }
}
int main(int argc,char**argv){
  if(argc!=6)return 2;
  int start=atoi(argv[1]),last=atoi(argv[2]),reps=atoi(argv[4]);k=atoi(argv[5]);
  L=atoi(argv[3]);
  for(m=start;m<=last;m++){
    n=m+L;assert(n<=N&&m<=M&&k>=2&&k<=3&&L>0);
    am=cm=mm=pm=totalA=totalC=0;tried=scCount=good=0;Aw=Cw=Mw=Pw="";
    if(reps<1)exhaustive();else search(reps);
    cout<<"m "<<m<<" L "<<L<<" n "<<n<<" tested "<<tried<<" sc "<<scCount<<" sync "<<good
      <<" A "<<am<<" C "<<cm<<" min "<<mm<<" port "<<pm<<endl
      <<"A "<<Aw<<"\nC "<<Cw<<"\nM "<<Mw<<"\nP "<<Pw<<endl;
  }
}
