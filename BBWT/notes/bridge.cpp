// Four distinct exceptions below p. The last gap receives every extra copy.
// Check universal paths via edges that lift identically for all padding.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using namespace std;
using A = array<int,4>;
using State = pair<A,A>;
constexpr int B = 35;
const A sortedOrder{0,1,2,3};
map<State,int> id;
vector<State> states;
vector<vector<int>> edges, back;

void edge(int src, int at, int t) {
    auto [ord,g]=states[src];
    int s=g[at]-t;
    g[at]=t;
    // Rotate to just after gap at. Each factor starts at a record minimum.
    A pred{}, len{};
    int first=4, marked=-1;
    for (int j=1; j<=4; ++j) {
        int i=(at+j)%4, x=ord[i];
        bool end=(j==4 || ord[(i+1)%4]<min(x,first));
        first=min(x,first);
        int target=end?first:ord[(i+1)%4];
        pred[target]=x;
        len[target]=g[i];
        if (i==3) marked=target;
    }
    // Full low rows in order of increasing depth, then increasing letter.
    A a=sortedOrder;
    sort(a.begin(),a.end(),[&](int i,int j){return len[i]!=len[j]?len[i]<len[j]:i<j;});
    A w{},h{};
    int prevpos=-1;
    for (int i=0;i<4;i++) {
        int x=a[i], pos=0;
        for (int y=0;y<4;y++) pos+=min(len[y]+1,len[x])+int(y<x && len[y]>=len[x]);
        w[i]=pred[x];
        h[(i+3)%4]=pos-prevpos-1;
        prevpos=pos;
    }
    h[3]+=s;
    if (prevpos!=B+3-s) throw logic_error("last row");
    auto push=[&](){
        int v=id.at({w,h});
        edges[src].push_back(v);
        back[v].push_back(src);
    };
    if (at==3) push(); // put all extra copies among singleton factors
    if (a[3]==marked) { // last full row moves, preceding gap grows
        rotate(w.begin(),w.begin()+3,w.end());
        rotate(h.begin(),h.begin()+3,h.end());
        push();
    }
}

int radius(const vector<vector<int>>& graph, bool clustered) {
    vector<int> d(states.size(),-1), q;
    int start=id.at({sortedOrder,A{0,0,0,B}});
    d[start]=0;
    q.push_back(start);
    for(size_t i=0;i<q.size();i++) {
        int u=q[i];
        for (int v: graph[u]) if(d[v]<0) {
            q.push_back(v);
            d[v]=d[u]+1;
        }
    }
    int r=0,miss=0;
    for(size_t i=0;i<d.size();i++) if(states[i].second[3]>=(clustered?B:B-30)) {
        if(d[i]<0) ++miss;
        r=max(r,d[i]);
    }
    cout<<"visited "<<q.size()<<" required misses "<<miss<<" radius "<<r<<endl;
    if(miss) throw logic_error("missing path");
    return r;
}

int main() {
    A a=sortedOrder;
    do {
        for(int i=0;i<=B;i++) for(int j=0;j<=B-i;j++) for(int k=0;k<=B-i-j;k++) {
            State v{a,A{i,j,k,B-i-j-k}};
            id.emplace(v,int(states.size()));
            states.push_back(v);
        }
    } while(next_permutation(a.begin(),a.end()));
    if(id.size()!=4*(B+1)*(B+2)*(B+3)) throw logic_error("vertices");
    edges.resize(id.size());
    back.resize(id.size());
    for(size_t i=0;i<states.size();i++)
        for(int j=0;j<4;j++) for(int t=0;t<=states[i].second[j];t++) edge(int(i),j,t);
    int in=radius(back,false);
    int out=radius(edges,true);
    if(in>7 || out>4) throw logic_error("bridge radius");
    cout<<"bridge "<<in+out<<endl;
}
