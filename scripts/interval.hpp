#pragma once
#include <algorithm>
#include <cstdint>

// H and T for half-open subwords [i,j). Each count is bounded by the
// Catalan number of its length, so 64 bits suffice through length 16.
using Count = std::uint64_t;
constexpr int limit = 8;
constexpr int width = 2*limit + 1;

struct Counts {

    int w[width]{};
    Count h[width][width]{}, t[width][width]{};

    Counts() {
        for (int i=0; i<width; ++i) h[i][i] = t[i][i] = 1;
    }

    void append(int j, int x) {
        w[j] = x;
        int lo=0, hi=j;
        bool dead=false;
        for (int i=j; i>=0; --i) {
            Count a=0, b=0;
            if (i<j && w[i]>x) dead=true;
            if (i<j && w[i]==x) { hi=i; lo=std::max(lo,i+1); }
            if (!dead) {
                for (int k=i; k<=hi; ++k) a += h[i][k]*h[k][j];
                for (int k=std::max(i,lo); k<=j; ++k) b += t[i][k]*t[k][j];
            }
            h[i][j+1]=a; t[i][j+1]=b;
        }
    }
};
