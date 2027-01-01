// All ordered pairs of arbitrary maps on five labelled states.
// Start with no merged pairs and grow the ball of the diagonal.
// An extremal path exists iff exactly one new pair joins at each of ten steps.
// Independently compare the resulting labelled set to all relabellings of C_5.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <utility>
#include <fstream>
using Map=std::array<unsigned,5>;
using Pre=std::array<uint16_t,11>;
int main(){
  std::array<Map,3125> m{};
  std::array<Pre,3125> incoming{};
  unsigned id[5][5]{},count=0;
  for(unsigned i=0;i<5;i++) for(unsigned j=i+1;j<5;j++) id[i][j]=id[j][i]=++count;
  for(unsigned k=0;k<3125;k++) {
    auto q=k;
    for(auto& v:m[k]) {v=q%5;q/=5;}
    for(unsigned i=0;i<5;i++)for(unsigned j=i+1;j<5;j++)
      incoming[k][id[m[k][i]][m[k][j]]]|=1u<<id[i][j];
  }
  using Table=std::pair<Map,Map>;
  std::set<Table> expected,actual;
  Map seq{0,1,2,3,4};
  do{
    Map u{},f{};
    for(unsigned i=0;i<5;i++){ u[seq[i]]=seq[(i+1)%5];f[seq[i]]=seq[i==4?0:i];}
    expected.insert({u,f});expected.insert({f,u});
  }while(std::next_permutation(seq.begin(),seq.end()));
  unsigned long long trials=0;
  for(unsigned i=0;i<3125;i++)for(unsigned j=0;j<3125;j++){
    ++trials;
    unsigned seen=1,frontier=0;
    for(int step=1;step<=10;step++){
       unsigned add=(incoming[i][frontier]|incoming[j][frontier])&~seen;
       if(!add || (add&(add-1)))break;
       seen|=add;
       frontier=__builtin_ctz(add);
    }
    if(seen==2047) actual.insert({m[i],m[j]});
  }
  std::cout<<"All labelled ordered binary tables at n=5: "<<trials<<"\nMaximum finite distance 10: "<<actual.size()<<"\nRelabelled C5 including letter swaps: "<<expected.size()<<"\nEqual as sets: "<<(actual==expected?"yes":"no")<<'\n';
  return !(trials==9765625 && expected.size()==240 && actual==expected);
}
