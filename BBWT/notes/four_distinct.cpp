// Forward BBWT diameter with four distinct exceptions. Build the incoming
// lists by stable-sort inversion. All shifts are free. Compile with C++17.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Word = std::string;
using Row = std::array<std::uint64_t, 16>;

Word canonical(const Word& s) {
    auto i = s.find('a'); // a is always the smallest exception
    return s.substr(i) + s.substr(0, i);
}

Word decode(const Word& last, int rank) {
    // Letters a..d are exceptional, x represents the bulk letter of
    // rank 0..4. The first column fixes the permutation row offsets.
    int n = int(last.size());
    std::vector<int> next(n);
    int slot = rank;
    for (int i = 0; i < n; ++i) {
        if (last[i] == 'x') next[slot++] = i;
        else {
            int j = last[i] - 'a';
            next[j < rank ? j : j+n-4] = i;
        }
    }
    Word result;
    std::vector<char> seen(n);
    for (int i = 0; i < n; ++i) if (!seen[i]) {
        Word factor;
        int j = i;
        do {
            seen[j] = 1;
            j = next[j];
            factor.push_back(last[j]);
        } while (j != i);
        result = factor + result;
    }
    return canonical(result);
}

void check(int k, int rank) {
    std::unordered_map<Word, int> id;
    std::vector<Word> words;
    Word order = "bcd";
    do {
        for (int i = 0; i <= k; ++i)
        for (int j = 0; j <= k-i; ++j)
        for (int l = 0; l <= k-i-j; ++l) {
            Word w = "a" + Word(i,'x') + order[0] + Word(j,'x') +
                     order[1] + Word(l,'x') + order[2] + Word(k-i-j-l,'x');
            id.emplace(w, int(words.size()));
            words.push_back(w);
        }
    } while (std::next_permutation(order.begin(), order.end()));
    int size = int(words.size());
    if (size != (k+1)*(k+2)*(k+3) || int(id.size()) != size)
        throw std::logic_error("vertex count");
    std::vector<std::vector<int>> incoming(size);
    for (int i = 0; i < size; ++i) {
        incoming[i].push_back(i);
        const auto& w = words[i];
        for (int j = 0; j < k+4; ++j)
            incoming[i].push_back(id.at(decode(w.substr(j)+w.substr(0,j),rank)));
    }
    // A bit is a source. Propagate up to 1024 sources simultaneously.
    std::vector<Row> reach(size), out(size);
    std::uint64_t missed[5] = {};
    for (int lo = 0; lo < size; lo += 1024) {
        std::fill(reach.begin(), reach.end(), Row{});
        int width = std::min(size-lo, 1024);
        for (int i = 0; i < width; ++i)
            reach[lo+i][i/64] = std::uint64_t(1) << (i%64);
        for (int r = 1; r <= 4; ++r) {
            for (int v = 0; v < size; ++v) {
                Row bits{};
                for (int u : incoming[v])
                    for (int j = 0; j < 16; ++j) bits[j] |= reach[u][j];
                out[v] = bits;
                int left = width;
                for (auto mask : bits) left -= __builtin_popcountll(mask);
                missed[r] += left;
                if (r == 4 && left) {
                    for (int i = 0; i < width; ++i)
                        if (!((bits[i/64] >> (i%64)) & 1))
                            std::cerr << "unreached " << rank << ' ' << words[lo+i]
                                      << " -> " << words[v] << std::endl;
                }
            }
            reach.swap(out);
        }
    }
    std::cout << k << ' ' << rank << ' ' << size << ' ' << missed[3] << ' '
              << missed[4] << std::endl;
}

int main(int argc, char** argv) {
    for (int i = 1; i < argc; ++i) {
        int k = std::stoi(argv[i]);
        if (k < 1 || k > 60) throw std::invalid_argument("use 1..60");
        for (int rank = 0; rank <= 4; ++rank) check(k, rank);
    }
}
