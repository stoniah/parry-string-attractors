#include <cstdio>
#include <array>
#include <algorithm>
#include <cassert>
#include <functional>
using G=std::array<int,4>;
G order(G w){std::sort(w.begin(),w.end(),std::greater<int>());return w;}
std::array<G,24> code;
int trials[3]={},direct[3]={};
bool resolves(G first,int cost){
    for(int y=0;y<=first[3];++y){
      auto w=first;
      w[3]=y;w=order(w);
      int r=first[3]-y+4*w[3];
      int minsize=r;
      for(int q=1;q<=3;++q) minsize=std::min(minsize,q*(w[q-1]-w[q]-1));
      if(cost-r-3*std::max(0,minsize)<=0) return true;
    }
    return false;
}
bool works(int b,int c,int d,int cost,int x){
    auto w=order(G{b,c,d,x});
    for(auto T:code){
        G first{0,0,0,b-x+4*w[3]+T[3]};
        bool valid=true;
        for(int i=1;i<=3;i++){
            int t=i*(w[i-1]-w[i])+T[i-1]-T[i];
            if(t<0){valid=false;break;}
            first[i-1]=t;
        }
        if(!valid)continue;
        if(!resolves(first,cost))return false;
    }
    return true;
}
int main(){
    G perm{0,1,2,3};int idx=0;
    do{
        for(int i=0;i<4;i++)for(int j=0;j<i;j++)code[idx][i]+=perm[j]>perm[i];
        ++idx;
    }while(std::next_permutation(perm.begin(),perm.end()));
    assert(idx==24);
    for(int b=0;b<=363;b++) for(int c=0;c<=b;c++) for(int d=0;d<=c;d++){
         int h=b+c+d;if(h<31||h>363)continue;
         int stage=(h>77)+(h>244),goal=G{30,77,244,0}[stage];
         ++trials[stage];
         if(b+c-2*d<=goal){++direct[stage];continue;}
         int cost=2*b+c+d-goal;
         if(works(b,c,d,cost,d))continue;
         int x=0;while(x<=b&&!works(b,c,d,cost,x))x++;
         if(x>b){fprintf(stderr,"FAIL %d %d %d\n",b,c,d);return 1;}
    }
    for(int i=0;i<3;i++)printf("%d %d %d\n",i,trials[i],direct[i]);
}
