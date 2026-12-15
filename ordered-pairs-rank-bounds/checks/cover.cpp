// Independent exhaustive check of the two-image inequality. No word property is assumed.
#include <vector>
#include <iostream>
#include <algorithm>
#include <cassert>
using namespace std;
static int cnt(int z) { return __builtin_popcount((unsigned)z); }
int main() {
  for (int n=2;n<=5;++n) for(int r=1;r<n;++r) {
    int N=(1<<n)-1, P=(1<<r)-1, C=n-r;
    vector<int> cand;
    for (int i=1;i<N;++i) if(cnt(i)==r && i!=P) cand.push_back(i);
    vector<vector<int>> fam;
    for (int J=0;J<(1<<(int)cand.size());++J) {
      vector<int> F={P};
      int u=P;
      for(int j=0;j<(int)cand.size();++j) if(J>>j&1) F.push_back(cand[j]),u|=cand[j];
      if(u==N) fam.push_back(F);
    }
    long long tests=0, equal=0, strict=0;
    for(int e=0;e<(1<<(n*(n-1)/2));++e){
      int adj[5]={}, m[32]={}, p=0;
      for(int a=0;a<n;++a)for(int b=0;b<a;++b)if(e>>(p++)&1) adj[a]|=1<<b,adj[b]|=1<<a;
      for(int s=1;s<=N;++s)for(int a=0;a<n;++a)if(s>>a&1)m[s]+=cnt(adj[a]&s);
      assert(m[N]==2*cnt(e));
      for(auto &F:fam) {
        int d=0,k=0,z[5]={n,n,n,n,n};
        for(int U:F) {
          d=max(d,m[U]/2);
          k=max(k,cnt(U&~P));
          for(int a=0;a<n;++a)if(U>>a&1)z[a]=min(z[a],cnt(U&adj[a]));
        }
        int A=*max_element(z,z+n);
        int q=C-k;
        int rhs=2*C*C+4*d+2*q*A-q*q;
        assert(m[N]<=rhs && rhs<=2*C*C+4*d+A*A);
        equal+=m[N]==rhs;
        if(m[N]>2*C*C+4*d){
          if(strict==0) {
            cout<<"witness n="<<n<<" r="<<r<<" edges";
            for(int i=0;i<n;++i)for(int j=0;j<i;++j)if((adj[i]>>j)&1)cout<<" "<<j<<i;
            cout<<" sets";for(int U:F)cout<<" "<<U;
            cout<<" D="<<d<<" A="<<A<<"\n";
          }
          strict++;
        }
        tests++;
      }
    }
    cout<<"n="<<n<<" r="<<r<<" graphs_families="<<tests<<" exact="<<equal<<" above_without_star="<<strict<<"\n";
  }
  // Completeness of the leading term: K_{c,c} with all other vertices isolated.
  // The two covering sets omit respectively the first and second classes.
  for(int c=1;c<=80;++c){
    int m=0,internal=0;
    for(int i=0;i<2*c+5;++i)for(int j=0;j<i;++j){
      bool edge=j<c && i>=c && i<2*c;
      m+=edge;
      internal+=edge && ((i>=c && j>=c) || ((i<c || i>=2*c) && (j<c || j>=2*c)));
    }
    assert(m==c*c && internal==0);
  }
  // Necessity of additional information when there are many rare centers.
  // Graph K_{r,c}; P is its large side. Each outside vertex replaces one member of P.
  int r=600, c=200, D=r-1, a=r-1, edges=r*c;
  assert(edges>c*c+2*D && 2*edges<=2*c*c+4*D+a*a);
  cout<<"rare sample n="<<r+c<<" edges="<<edges<<" no_star="<<c*c+2*D<<" degree="<<a<<"\n";
}
