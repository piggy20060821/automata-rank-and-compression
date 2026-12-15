// Exact verification for all alphabets through n=9. Includes constants.
// Compile with c++ -O3 -std=c++17 audit_masks.cpp -o audit_masks
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
constexpr int N=10;
using A=array<int,N+1>;
using P=pair<int,int>;
int n,F,f[N+1],seen[1<<N],arcs[1<<N][N+1],bad;
long long counts,covered;
vector<int> units,divs;
vector<vector<P>> orbits;
vector<int> phi[N+1];
vector<int> cycl(int d){
    vector<int> a(d+1);a[0]=-1;a[d]=1;
    for(int i=1;i<d;++i) if(d%i==0){
        const auto &b=phi[i];
        int t=int(b.size())-1;
        vector<int> c(a.size()-t);
        for(int j=int(a.size())-1;j>=t;--j){
            c[j-t]=a[j];
            for(int z=0;z<=t;++z)a[j-t+z]-=c[j-t]*b[z];
        }
        for(int z:a)assert(z==0);
        a=c;
    }
    return a;
}
inline int bit(int k){return 1<<(k-1);}
inline bool nonzero(int t,int k){
    // coefficient of chi_k in chi_t composed with f
    A a{};
    for(int i=0;i<n;++i)++a[(t*f[i]+(n-k)*i)%n];
    const auto &b=phi[n];
    const int d=int(b.size())-1;
    for(int i=n-1;i>=d;--i) if(a[i]){
        int z=a[i];
        for(int j=0;j<=d;++j)a[i-d+j]-=z*b[j];
    }
    for(int i=0;i<d;++i)if(a[i])return true;
    return false;
}
void visit(){
    // Normalize f(0)=0 and take the least input translate, renormalized.
    // Translation changes no support and breaks exactly the same congruences.
    int stab=1;
    for(int s=1;s<n;++s){
        int i=1;
        for(;i<n;++i){
            int z=(f[(i+s)%n]-f[s]+n)%n;
            if(z<f[i])return;
            if(z>f[i])break;
        }
        if(i==n)++stab;
    }
    ++counts;
    assert(n%stab==0);
    covered+=n*(n/stab);
    int br=0;
    for(int d:divs){
        for(int i=d;i<n;++i) if((f[i]-f[i-d])%d){br|=bit(d);break;}
    }
    A row{};
    for(auto &orbit:orbits) if(nonzero(orbit[0].first,orbit[0].second))
        for(auto [t,k]:orbit)row[t]|=bit(k);
    // Dense maps can be dismissed by reachability from an included vertex.
    if(n>3){
        int strongly=F;
        for(int t=1;t<n;++t)strongly&=row[t]|bit(t);
        if(strongly==F)return;
    }
    for(int S=1;S<F;++S){
        int t=1;
        for(;t<n;++t)if((S&bit(t))&&(row[t]&~S))break;
        if(t<n)continue;
        ++seen[S];
        arcs[S][0]|=br;
        for(int j=1;j<n;++j)if(S&bit(j))arcs[S][j]|=row[j];
    }
}
void enumerate(int i){
    if(i==n){visit();return;}
    for(int x=0;x<n;++x){f[i]=x;enumerate(i+1);}
}
int cost(int d){
    int val=0;
    for(int p=2;d>1;++p)if(d%p==0){
        int q=1;
        while(d%p==0){q*=p;d/=p;}
        val+=q-q/p;
    }
    return val;
}
int main(int argc,char **argv){
    const int limit=argc>1?stoi(argv[1]):9;
    assert(limit<=N && limit>=2);
    for(int i=1;i<=N;++i)phi[i]=cycl(i);
    cout<<"n maps representatives admissible_spaces minimal_tests dimension_max\n";
    for(n=2;n<=limit;++n){
        counts=covered=bad=0;
        F=bit(n)-1;
        units.clear();divs.clear();orbits.clear();
        for(int i=0;i<=F;++i){seen[i]=0;for(int &x:arcs[i])x=0;}
        for(int u=1;u<n;++u){
            if(gcd(n,u)==1)units.push_back(u);
            if(u!=1&&n%u==0){divs.push_back(u);bad|=bit(u);}
        }
        set<P> used;
        for(int t=1;t<n;++t)for(int k=1;k<n;++k)if(!used.count({t,k})){
            vector<P> o;
            for(int u:units){
                P z={u*t%n,u*k%n};
                if(used.insert(z).second)o.push_back(z);
            }
            orbits.push_back(o);
        }
        enumerate(1);
        long long total=1;
        for(int i=0;i<n;++i)total*=n;
        assert(total==covered);
        int admissible=0, simple=0;
        set<int> dims;
        for(int S=1;S<F;++S){
            if(!seen[S]||arcs[S][0]!=bad)continue;
            ++admissible;
            dims.insert(n-1-__builtin_popcount(unsigned(S)));
            bool minimal=true;
            for(int t=1;t<n;++t)if(S&bit(t)){
                int comp=bit(t);
                for(int it=0;it<n;++it)for(int i=1;i<n;++i)
                    if(comp&bit(i))comp|=arcs[S][i];
                if(comp!=S)minimal=false;
            }
            if(!minimal)continue;
            ++simple;
            if(!divs.empty())for(int u:units)for(int t=1;t<n;++t)if(S&bit(t))
                assert(S&bit(u*t%n));
        }
        int mx=divs.empty()?n-2:n-1-cost(n);
        set<int> target;
        for(int i=1;i<=mx;++i)target.insert(i);
        assert(dims==target);
        cout<<n<<" "<<covered<<" "<<counts<<" "<<admissible<<" "<<simple<<" "<<mx<<endl;
    }
}
