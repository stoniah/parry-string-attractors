// Independent closed-ball search. Fixed length, ranks 0..6, no hash equality.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using Code = uint64_t;
constexpr int n = 21;

Code encode(const string& s) {
    Code v = 0;
    assert(s.size() == n);
    for (char c : s) {
        assert('a' <= c && c <= 'g');
        v = (v << 3) | (c - 'a');
    }
    return v;
}
string unpack(Code v) {
    string s(n, 'a');
    for (int i = n - 1; i >= 0; --i, v >>= 3) s[i] += v & 7;
    return s;
}
Code least(const string& s) {
    Code v = encode(s), best = v;
    for (int i = 1; i < n; ++i) {
        v = (v >> 3) | ((v & 7) << (3 * (n - 1)));
        best = min(v, best);
    }
    return best;
}
string inverseB(const string& s) {
    int pos[7] = {}, lf[n];
    for (char c : s) ++pos[c - 'a'];
    int sum = 0;
    for (int& x : pos) {
        int count = x;
        x = sum;
        sum += count;
    }
    for (int i = 0; i < n; ++i) lf[i] = pos[s[i] - 'a']++;
    bool done[n] = {};
    string t;
    t.reserve(n);
    for (int i = 0; i < n; ++i)
        for (int j = i; !done[j]; j = lf[j]) {
            done[j] = true;
            t += s[j];
        }
    reverse(t.begin(), t.end());
    return t;
}
string forwardB(const string& s) {
    struct Row { int begin, end, at; } rows[n];
    for (int i = 0; i < n;) {
        int j = i + 1, k = i;
        while (j < n && s[k] <= s[j]) {
            k = s[k] == s[j] ? k+1 : i;
            ++j;
        }
        int p = j-k;
        while (i <= k) {
            for (int t = i; t < i+p; ++t) rows[t] = {i,i+p,t};
            i += p;
        }
    }
    sort(rows, rows+n, [&](Row x, Row y) {
        int len = x.end-x.begin + y.end-y.begin;
        for (int i = 0; i < len; ++i) {
            if (s[x.at] != s[y.at]) return s[x.at] < s[y.at];
            if (++x.at == x.end) x.at = x.begin;
            if (++y.at == y.end) y.at = y.begin;
        }
        return false;
    });
    string t;
    t.reserve(n);
    for (Row r : rows) t += s[(r.at == r.begin ? r.end : r.at) - 1];
    return t;
}
using Ball = vector<Code>;
Ball expand(const Ball& old, bool back) {
    Ball out = old;
    out.reserve((n+1)*old.size());
    for (Code v : old) {
        string s = unpack(v);
        for (int i = 0; i < n; ++i) {
            string t = back ? inverseB(s) : forwardB(s);
            if (old.size() < 1000) assert((back ? forwardB(t) : inverseB(t)) == s);
            out.push_back(least(t));
            rotate(s.begin(), s.begin()+1, s.end());
        }
    }
    sort(out.begin(),out.end());
    out.erase(unique(out.begin(),out.end()),out.end());
    return out;
}
void check(string x, const vector<pair<int,int>>& moves, bool full) {
    string y = x;
    sort(y.begin(),y.end());
    string next = y;
    assert(next_permutation(next.begin(),next.end()) && next == x);
    assert(least(x) == encode(x));
    bool one = false;
    string s = x;
    for (int i = 0; i < n; ++i) {
        string t = inverseB(s);
        assert(forwardB(t) == s);
        if (least(t) == encode(y)) {
            cout << x << " inverse after left shift " << i << " gives " << t << endl;
            one = true;
        }
        rotate(s.begin(), s.begin()+1, s.end());
    }
    assert(one);
    for (auto [i,j] : moves) {
        rotate(s.begin(),s.begin()+i,s.end());
        string t = forwardB(s);
        assert(inverseB(t) == s);
        s = t;
        rotate(s.begin(),s.begin()+j,s.end());
    }
    assert(s == y);
    if (!full) return;
    Ball f{encode(x)}, r{encode(y)};
    for (size_t j = 1; 2*j < moves.size(); ++j) {
        f = expand(f,false);
        r = expand(r,true);
        cout << "radius " << j << " closed " << f.size() << " " << r.size() << endl;
    }
    Ball overlap;
    set_intersection(f.begin(),f.end(),r.begin(),r.end(),back_inserter(overlap));
    assert(overlap.empty());
    cout << "exact forward " << moves.size() << ", mixed 1" << endl;
}
int main(int argc, char** argv) {
    bool full = argc == 1;
    assert(full || (argc == 2 && string(argv[1]) == "--paths"));
    check("aaaaabbbbbccccddddede", {{1,2},{3,0},{15,4},{13,17},{12,12},{11,19},
                                    {6,5},{1,17},{5,0}}, full);
    check("aabbbbcccdddeeefffgfg", {{1,2},{7,2},{7,2},{14,3},{1,0},{16,13},
                                    {5,14},{4,14},{7,0},{12,15},{0,4}}, full);
}
