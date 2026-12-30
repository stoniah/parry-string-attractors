// Reduce H = sum of the three smallest gaps. See extreme.md.
// The fourth coordinate is designated, carrying any extra padding.
#include <algorithm>
#include <array>
#include <functional>
#include <iostream>
using namespace std;

using Four = array<int,4>;

Four lengths(Four g, int x) {
    g[3]=x;
    sort(g.begin(),g.end(),greater<int>());
    return g;
}

// The second cut may depend on the exact outcome of the first.
// Only lower bounds for the second output are needed.
bool finish(Four g, int required) {
    auto works = [&](int y) {
        if(y<0 || y>g[3]) return false;
        auto [l,m,n,p]=lengths(g,y);
        int r=g[3]-y+4*p;
        int least=max(0,min({l-m-1,2*(m-n)-2,3*(n-p)-3,r}));
        return r+3*least>=required;
    };
    // These trials only change search order.
    int v=max({g[0],g[1],g[2]});
    for(int y:{v/3,v/4,v/5,v/6,0}) if(works(y)) return true;
    for(int y=1;y<=g[3];y++) if(works(y)) return true;
    return false;
}

bool reduce_sum(int b, int c, int d, int goal) {
    int h=b+c+d;
    if(h-3*d<=goal) return true;
    auto works = [&](int x) {
        if(x<0 || x>b) return false;
        auto [l,m,n,p]=lengths({b,c,d,b},x);
        // Include all digit triples giving nonnegative gaps, even unrealizable ones.
        for(int i=0;i<2;i++) for(int j=0;j<3;j++) for(int t=0;t<4;t++) {
            Four g{l-m-i,2*(m-n)+i-j,3*(n-p)+j-t,b-x+4*p+t};
            if(*min_element(g.begin(),g.end())<0) continue;
            if(!finish(g,h+b-goal)) return false;
        }
        return true;
    };
    for(int x:{d,b/6,b/4,b/3,(b+2*c)/3,(c+d)/2,(b-c)/2}) if(works(x)) return true;
    for(int x=0;x<=b;x++) if(works(x)) return true;
    return false;
}

int main() {
    int count=0;
    for(int h=31;h<=363;h++) {
        int goal=h<=77?30:h<=244?77:244;
        for(int d=0;3*d<=h;d++) for(int c=d;d+2*c<=h;c++) {
            int b=h-c-d;
            if(!reduce_sum(b,c,d,goal)) {
                cerr<<"failure "<<b<<" "<<c<<" "<<d<<" goal "<<goal<<endl;
                return 1;
            }
            count++;
        }
        if(h==77 || h==244 || h==363) cout<<h<<" -> "<<goal<<" cumulative "<<count<<endl;
    }
    return count!=1366396;
}
