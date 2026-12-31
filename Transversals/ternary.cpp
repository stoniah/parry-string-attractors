// Enumerate ternary words with equal content, fixing order of first appearance.
#include <algorithm>
#include <limits>
#include <iostream>
#include <string>
#include <vector>
#include <map>

using namespace std;
int m, n, best;
int w[30], pos[3][10], hist[3];
vector<string> winners;
long long tested, exact;
static_assert(numeric_limits<unsigned>::digits >= 27);
int edges(int i){
    return (i == 0 ? 0 : (1<<(w[i-1]*3+w[i]))) |
           (i+1 == n ? 0 : (1<<(w[i]*3+w[i+1])));
}
void consider(int graph){
    ++tested;
    bool periodic = true;
    for(int i=0;i<n;++i) periodic &= w[i]==i%3;
    if(periodic) return;
    // Each bit represents a position. First filter by all distinct bigrams.
    unsigned choices[1000];
    int p=0, mask[3][10];
    for(int i=0;i<3;i++) for(int j=0;j<m;j++) mask[i][j]=edges(pos[i][j]);
    for(int i=0;i<m;i++) for(int j=0;j<m;j++){
        int need = graph & ~(mask[0][i]|mask[1][j]);
        if(__builtin_popcount(need)>2) continue;
        for(int k=0;k<m;k++) if(!(need & ~mask[2][k]))
            choices[p++]=(1u<<pos[0][i])|(1u<<pos[1][j])|(1u<<pos[2][k]);
    }
    if(!p||p<best)return;
    ++exact;
    string s;
    for(int i=0;i<n;i++)s+=char('0'+w[i]);
    for(int l=3;l<=n;l++){
        // Positions of every occurrence, grouped by the literal factor.
        map<string,unsigned> hits;
        for(int i=0;i+l<=n;i++)hits[s.substr(i,l)]|=((1u<<l)-1)<<i;
        for(const auto &[v,h]:hits){
            int q=0;
            for(int j=0;j<p;j++)if(choices[j]&h)choices[q++]=choices[j];
            p=q;
            if(p<best)return;
        }
    }
    if(p>best){best=p;winners.clear();}
    if(p==best)winners.push_back(s);
}
void dfs(int i,int next,int graph){
    if(i==n) {consider(graph);return;}
    // next is the first unused symbol. Each label occurs at most m times.
    for(int c=0;c<=min(2,next);c++)if(hist[c]<m){
        int g=graph | (i?(1<<(3*w[i-1]+c)):0);
        if(__builtin_popcount(g)>6)continue;
        w[i]=c;pos[c][hist[c]++]=i;
        dfs(i+1,max(next,c+1),g);
        --hist[c];
    }
}
int main(){
    for(m=2;m<=9;m++){
        n=3*m;best=0;tested=exact=0;winners.clear();
        dfs(0,0,0);
        string witness(m,'0');
        for(int i=0;i<m;i++) witness+="12";
        if(best!=2*m*(m-1) || find(winners.begin(),winners.end(),witness)==winners.end())
            return 1;
        cout<<m<<" best "<<best<<" leaves "<<tested<<" full "<<exact<<" winners "<<winners.size()<<endl;
        for(auto &s:winners)cout<<s<<" ";
        cout<<endl;
    }
}
