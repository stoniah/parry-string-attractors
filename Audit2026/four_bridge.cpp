#include <algorithm>
#include <vector>
#include <iostream>
#include <cassert>
using namespace std;
struct W{int a[4],g[4];};
int c3(int u){return u*(u-1)*(u-2)/6;}
int c2(int u){return u*(u-1)/2;}
int id(W w){
 int z=0;
 for(int i=0;i<4;i++){z*=4-i; for(int j=i+1;j<4;j++)z+=w.a[j]<w.a[i];}
 int t=w.g[0]+w.g[1]+w.g[2];
 return z*c3(38)+c3(t+2)+c2(w.g[0]+w.g[1]+1)+w.g[0];
}
int N=c3(38)*24;
vector<vector<int>> edges(N), revs(N);
void insert(W src,W out,int mark,int into){
 auto rot=[](W w,int m){W t{};for(int i=0;i<4;i++) {t.a[i]=w.a[(i+1+m)%4];t.g[i]=w.g[(i+1+m)%4];} return id(t);};
 int s=rot(src,mark), e=rot(out,into);
 edges[s].push_back(e);revs[e].push_back(s);
}
void step(W w,int s){
 int len[4],from[4];
 for(int i=0;i<4;){
  int j=i+1;while(j<4 && w.a[j]>w.a[i])j++;
  for(int r=i;r<j;r++){
   int u=w.a[r+1==j? i:r+1];len[u]=w.g[r];from[u]=r;
  }
  i=j;
 }
 W out{}; int idx=0,last=-1,remain=4;
 for(int depth=0;remain;depth++) for(int letter=0;letter<4;letter++) if(depth<=len[letter]){
  if(depth<len[letter]) out.g[(idx+3)%4]++;
  else {last=from[letter];out.a[idx++]=w.a[last];remain--;}
 }
 out.g[3]+=s; w.g[3]+=s;
 insert(w,out,3,3);insert(w,out,last,2);
}
void radius(vector<vector<int>>& graph,int maxsum){
 vector<int> d(N,-1),q{0};d[0]=0;
 for(int i=0;i<(int)q.size();i++)for(int x:graph[q[i]])if(d[x]==-1){d[x]=d[q[i]]+1;q.push_back(x);}
 int r=0,n=0;
 for(int i=0;i<N;i++) if(i%c3(38)<c3(maxsum+3)){assert(d[i]>=0);n++;r=max(r,d[i]);}
 cout<<q.size()<<" "<<n<<" "<<r<<endl;
}
int main(){
 W x{{0,1,2,3},{}};
 do{
 auto& [a,b,c,d]=x.g;
 for(a=0;a<=35;a++)for(b=0;a+b<=35;b++)for(c=0;a+b+c<=35;c++)for(d=0;a+b+c+d<=35;d++)step(x,35-a-b-c-d);
 }while(next_permutation(x.a,x.a+4));
 radius(revs,30);radius(edges,0);
}
