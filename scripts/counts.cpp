// Read normalized words with at most seven letters for the independent test.
#include "interval.hpp"
#include <iostream>
#include <string>

int main() {
    std::string word;
    while (std::cin >> word) {
        if (word.size()>7 || word.find_first_not_of("1234567")!=std::string::npos) return 2;
        Counts c;
        const int n = static_cast<int>(word.size());
        for (int j=0; j<n; ++j) c.append(j,word[j]-'0');
        Count d=0;
        for (int k=0; k<=n; ++k) d+=c.h[0][k]*c.h[k][n];
        std::cout << c.h[0][n] << ' ' << c.t[0][n] << ' ' << d << '\n';
    }
}
