// Four exceptional letters above p. See extreme.md for the two lifting rules.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

using Four = array<int,4>;
struct Word { Four a, g; }; // exception order and gaps AFTER letters
constexpr int choose3(int u) { return u*(u-1)*(u-2)/6; }
constexpr int choose2(int u) { return u*(u-1)/2; }
constexpr int B = 35, stride = choose3(B+3), N = 24*stride;
vector<vector<int>> edges(N), revs(N);

int id(const Word& w) {
    // Lehmer rank, then triples ordered by total, first pair sum, first entry.
    int z=0;
    for(int i=0;i<4;i++) {
        z*=4-i;
        for(int j=i+1;j<4;j++) z+=w.a[j]<w.a[i];
    }
    int t=w.g[0]+w.g[1]+w.g[2];
    return z*stride+choose3(t+2)+choose2(w.g[0]+w.g[1]+1)+w.g[0];
}

int marked(const Word& w, int mark) {
    Word t{};
    for(int i=0;i<4;i++) {
        t.a[i]=w.a[(i+1+mark)%4];
        t.g[i]=w.g[(i+1+mark)%4];
    }
    return id(t);
}

void insert(const Word& src, const Word& out, int mark, int into) {
    int s=marked(src,mark), e=marked(out,into);
    edges[s].push_back(e);
    revs[e].push_back(s);
}

void step(Word w, int s) {
    // g[3] is the leading token run. There are s trailing singleton factors.
    Four len{}, from{};
    int maxdepth=0, first=0;
    for(int i=0;i<4;i++) {
        len[w.a[i]]=w.g[(i+3)%4];
        maxdepth=max(maxdepth,len[w.a[i]]);
    }
    for(int i=0;i<4;i++) {
        int j=(i+1)%4;
        int x=w.a[j], y=w.a[first];
        if(!j || len[x]>len[y] || (len[x]==len[y] && x<y)) {
            from[y]=i; // the current factor ends at i
            if(j) first=j; // retain the minimum at the final closure
        } else from[x]=i;
    }
    Word out{};
    int idx=0;
    for(int depth=maxdepth;depth>=0;--depth) {
        for(int x=0;x<4;x++) if(depth<=len[x]) {
            if(depth==len[x]) out.a[idx++]=w.a[from[x]];
            else out.g[idx-1]++;
        }
    }
    // Rotate the leading singleton rows to the outside gap.
    out.g[3]+=s;
    w.g[3]+=s;
    insert(w,out,3,3);
    insert(w,out,(first+3)%4,0);
}

void radius(const vector<vector<int>>& graph,int maxsum,int limit) {
    vector<int> d(N,-1), q{0}; // abcd with all 35 copies in the mark
    d[0]=0;
    for(size_t i=0;i<q.size();i++) for(int x:graph[q[i]]) if(d[x]==-1) {
        d[x]=d[q[i]]+1;
        q.push_back(x);
    }
    int r=0,n=0;
    for(int i=0;i<N;i++) if(i%stride<choose3(maxsum+3)) {
        if(d[i]<0 || d[i]>limit) throw logic_error("bridge radius");
        n++;
        r=max(r,d[i]);
    }
    cout<<"visited "<<q.size()<<" required "<<n<<" radius "<<r<<endl;
}

int main() {
    Word x{{0,1,2,3},{}};
    do {
        auto& [a,b,c,d]=x.g;
        for(a=0;a<=B;a++) for(b=0;a+b<=B;b++)
        for(c=0;a+b+c<=B;c++) for(d=0;a+b+c+d<=B;d++)
            step(x,B-a-b-c-d);
    } while(next_permutation(x.a.begin(),x.a.end()));
    radius(revs,30,7);
    radius(edges,0,3);
}
