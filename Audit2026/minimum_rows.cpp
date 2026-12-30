// Independent Duval and periodic row checks. Do not define NDEBUG.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
struct Row {
  int start, length, shift;
};
string bbwt(string const &s, char &head) {
  Row rows[128]; int n=s.size(), i=0;
  while(i<n){
    int j=i+1,k=i;
    while(j<n && s[k]<=s[j]){
      if(s[k]==s[j]) k++; else k=i; j++;
    }
    int step=j-k;
    while(i<=k){
      for(int l=0;l<step;l++) rows[i+l]={i,step,l};
      i+=step;
    }
  }
  auto less=[&](Row const &a, Row const &b){
    int x=a.shift,y=b.shift;
    for(int u=0;u<a.length+b.length;u++) {
      if(s[a.start+x]!=s[b.start+y]) return s[a.start+x]<s[b.start+y];
      if(++x==a.length)x=0;
      if(++y==b.length)y=0;
    }
    return false;
  };
  sort(rows,rows+n,less);
  int pos=0;
  while(rows[pos].length==1 && s[rows[pos].start]=='0')pos++;
  Row first=rows[pos];head='?';
  for(i=0;i<first.length;i++){
    char c=s[first.start+(first.shift+i)%first.length];
    if(c!='0'){head=c;break;}
  }
  assert(head!='?');
  string out(n,' ');
  for(i=0;i<n;i++){
    Row a=rows[i];
    out[i]=s[a.start+(a.shift?a.shift:a.length)-1];
  }
  rotate(out.begin(),out.begin()+pos,out.end());
  assert(out[0]!='0');
  return out;
}
string rot(string const &s,int at){return s.substr(at)+s.substr(0,at);}
void check_base(){
  unordered_map<string,int> id;
  vector<vector<int>> next,prev;
  vector<int> near,block;
  string perm="abcd";
  int k=35,count=0,changes=0;
  do{
    for(int a=0;a<=k;a++)for(int b=0;b<=k-a;b++)for(int c=0;c<=k-a-b;c++){
      int d=k-a-b-c;
      string s=perm[0]+string(a,'0')+perm[1]+string(b,'0')+perm[2]+string(c,'0')+perm[3]+string(d,'0');
      int x=id.size();
      assert(id.emplace(s,x).second);
      if(d>=5)near.push_back(x);
      if(d==k)block.push_back(x);
    }
  }while(next_permutation(perm.begin(),perm.end()));
  next.resize(id.size());prev.resize(id.size());
  auto add=[&](int a,int b){next[a].push_back(b);prev[b].push_back(a);};
  for(auto&kv:id){
    string s=kv.first;
    for(int l=0;l<=k+3-int(s.find_last_not_of('0'));l++){
      string cut=rot(s,s.size()-l);
      char head,extra;
      string out=bbwt(cut,head);
      int target=id.at(out);
      add(kv.second,target);
      int at=cut.find(head),second=out.find_first_not_of('0',1);
      add(id.at(rot(cut,at)),id.at(rot(out,second)));
      int h=1+(count%11);
      string pad(h,'0');
      string result=bbwt(cut.substr(0,at)+pad+cut.substr(at),extra);
      assert(head==extra && result==out.substr(0,1)+pad+out.substr(1));
      if(count%37==0) assert(bbwt(cut+pad,extra)==out+pad);
      if(at!=l)changes++;
      count++;
    }
  }
  cout<<"vertices "<<id.size()<<" cuts "<<count<<" inner "<<changes<<endl;
  auto bfs=[&](vector<vector<int>>&G,vector<int>&dest){
    int center=id.at("abcd"+string(k,'0'));
    vector<int> q{center},d(id.size(),-1);
    d[center]=0;
    for(size_t i=0;i<q.size();i++)for(int v:G[q[i]])if(d[v]==-1){
      d[v]=1+d[q[i]];q.push_back(v);
    }
    map<int,int> hist;
    for(int v:dest) hist[d[v]]++;
    cout<<"seen "<<q.size()<<" target "<<dest.size()<<endl;
    assert(hist.begin()->first>=0 && hist.rbegin()->first<=(dest.size()==24?3:7));
    for(auto [r,m]:hist) cout<<r<<"="<<m<<" ";
    cout<<endl;
  };
  bfs(prev,near);bfs(next,block);
}

int main(){
 check_base();
int worst=0,all=0;
 for(int k=0;k<35;k++){
  unordered_map<string,int> id;
  string perm="abcd";
  do{
    for(int a=0;a<=k;a++)for(int b=0;b<=k-a;b++)for(int c=0;c<=k-a-b;c++){
      int d=k-a-b-c;
      string s=perm[0]+string(a,'0')+perm[1]+string(b,'0')+perm[2]+string(c,'0')+perm[3]+string(d,'0');
      int x=id.size();
      assert(id.emplace(s,x).second);
    }
  }while(next_permutation(perm.begin()+1,perm.end()));
  vector<vector<int>> next(id.size()),prev(id.size());
  for(auto&kv:id){
    for(int l=0;l<k+4;l++){
      char head;
      string out=bbwt(rot(kv.first,l),head);
      int target=id.at(rot(out,out.find('a')));
      next[kv.second].push_back(target);
      prev[target].push_back(kv.second);
      all++;
    }
  }
  auto bfs=[&](vector<vector<int>>&G){
    int center=id.at("abcd"+string(k,'0'));
    vector<int> q{center},d(id.size(),-1);
    d[center]=0;
    for(size_t i=0;i<q.size();i++)for(int v:G[q[i]])if(d[v]==-1){
      d[v]=1+d[q[i]];q.push_back(v);
    }
    assert(q.size()==id.size());
    return d[q.back()];
  };
  int to=bfs(prev),from=bfs(next);
  worst=max(worst,to+from);
  cout<<k<<" "<<id.size()<<" "<<to<<" "<<from<<endl;
 }
 assert(worst==7 && all==13818168);
 cout<<"max route "<<worst<<" cuts "<<all<<endl;
}
