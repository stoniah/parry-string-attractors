// Standalone C++17 audit. No imported transform or LF-based inverse.
// Enumerate each multiset once, then every permutation in lexical order.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Enable assertions
#endif

static string forward_column(const string& w) {
    // Merge adjacent increasing Lyndon factors until the list is descending.
    string f[10];
    int m = 0;
    for (char c : w) {
        f[m++] = string(1,c);
        while (m >= 2 && f[m-2] < f[m-1]) {
            f[m-2] += f[m-1];
            --m;
        }
    }
    pair<uint64_t,char> items[10];
    int n = int(w.size()), used = 0;
    for (int j=0; j<m; ++j) {
        int p = int(f[j].size());
        for (int i=0; i<p; ++i) {
            // n symbols suffice: same factor or periods summing to at most n.
            uint64_t key = 0;
            for (int h=0; h<n; ++h)
                key = (key << 4) + (f[j][(i+h)%p]-'a');
            items[used++] = {key, f[j][(i+p-1)%p]};
        }
    }
    assert(used == n);
    sort(items, items+n);
    string result;
    for (int i=0; i<n; ++i) {
        if (i && items[i].first == items[i-1].first)
            assert(items[i].second == items[i-1].second);
        result += items[i].second;
    }
    return result;
}

static uint64_t patterns=1, hard=0, legal=0, cuts=0, jumps=0, saved=0;

static void audit(const string& goal, bool four) {
    int n = int(goal.size());
    unordered_map<string,string> inverse;
    string w = goal;
    do {
        if (four && w.back() > 'd') continue;
        bool fresh = inverse.emplace(forward_column(w), w).second;
        assert(fresh);
    } while (next_permutation(w.begin(), w.end()));

    int k = int(count(goal.begin(),goal.end(),'a'));
    bool repeated = goal.back()=='d' && count(goal.begin(),goal.end(),'b')>=2 &&
                    count(goal.begin(),goal.end(),'c')>=2;
    for (const auto& entry : inverse) {
        const string& L = entry.first;
        const string& y = entry.second;
        if (!four) {
            ++patterns;
            hard += repeated;
        }
        if (L.back()!='a') continue;
        for (int t=0; t<n-k; ++t) {
            if (L.compare(n-t-1,t,goal,n-t,t)!=0) break;
            char x = goal[n-t-1];
            int m = int(lower_bound(goal.begin(),goal.end(),x)-goal.begin());
            int r = n-t-m;
            assert(m>0 && r>0);
            int batch = (r+m-1)/m;
            string z = goal.substr(n-t);
            reverse(z.begin(),z.end());
            z = "a"+z+x;
            auto split = y.find(z);
            assert(split!=string::npos);
            if (four) ++legal;
            bool found=false;
            for (;split!=string::npos;split=y.find(z,split+1)) {
                if (four) ++cuts;
                bool many = y.compare(split,z.size()+batch-1,z+string(batch-1,x))==0;
                if (found && !four) break;
                string cut = y.substr(split+1)+y.substr(0,split+1);
                string out = forward_column(cut);
                assert(out.front()=='a');
                int u = t+(many?batch:1);
                assert(out.compare(n-u,u,goal,n-u,u)==0);
                if (many) found=true;
            }
            assert(found);
            if (!four) { ++jumps; saved+=batch>1; }
        }
    }
}

int main() {
    // Each composition into positive multiplicities is specified by separators.
    for (int n=1; n<=10; ++n) for (int mask=0; mask<(1<<(n-1)); ++mask) {
        string goal="a";
        for (int i=0;i<n-1;++i) goal+=char(goal.back()+((mask>>i)&1));
        if (n<=9) audit(goal,false);
        if (n>=2 && goal.back()<='d') {
            // A d-letter order type has binomial(4,d) embeddings.
            const int embeddings[] = {4,6,4,1};
            auto old = legal, prev = cuts;
            audit(goal,true);
            int more = embeddings[goal.back()-'a']-1;
            legal += (legal-old)*more;
            cuts += (cuts-prev)*more;
        }
    }
    cout<<"patterns "<<patterns<<" hard "<<hard<<" stages "<<legal
        <<" cuts "<<cuts<<" jump stages "<<jumps<<" nontrivial "<<saved<<endl;
    assert(patterns==7685706 && hard==108904 && cuts==665026);
}
