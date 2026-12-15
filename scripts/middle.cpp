// Search bounded-multiplicity blocks B with D_H(B) = T(B) prime.
// Every eligible B ends in its maximum, either fresh or repeated.
#include "interval.hpp"
#include <iostream>
#include <string>

bool prime(Count d) {
    if (d<2) return false;
    for (Count i=2; i*i<=d; ++i) if (d%i==0) return false;
    return true;
}

struct Middle : Counts {
    int used[width]{};
    Count tested[width]{};
    bool found=false;

    void check(int j, int x) {
        ++tested[j+1];
        append(j,x);
        Count p=t[0][j+1];
        if (p<2) return;
        Count d=0;
        for (int k=0; k<=j+1; ++k) d+=h[0][k]*h[k][j+1];
        if (d!=p || !prime(p)) return;
        found=true;
        std::cout << "prime " << p << " block";
        for (int k=0; k<=j; ++k) std::cout << " " << w[k];
        std::cout << std::endl;
    }

    // Prefix of length j, normalized alphabet 1,...,x. Order-preserving
    // changes of rank leave every previously computed interval unchanged.
    void scan(int j, int x, int depth) {
        check(j,x+1);
        if (x && used[x]==1) check(j,x);
        if (j==depth) return;
        for (int k=1; k<=x; ++k) if (used[k]==1) {
            used[k]=2;
            append(j,k);
            scan(j+1,x,depth);
            used[k]=1;
        }
        // Insert a fresh rank at each possible position, from high to low.
        for (int k=x+1; k>0; --k) {
            if (k<=x) {
                used[k+1]=used[k];
                for (int i=0; i<j; ++i) if (w[i]==k) ++w[i];
            }
            used[k]=1;
            append(j,k);
            scan(j+1,x+1,depth);
        }
        for (int i=0; i<j; ++i) --w[i];
        for (int k=1; k<=x; ++k) used[k]=used[k+1];
    }
};

int main(int argc, char** argv) {
    int bound = argc==1 ? 10 : std::stoi(argv[1]);
    if (bound<1 || bound>12) return 2;
    Middle s;
    s.scan(0,0,bound-1);
    for (int i=1; i<=bound; ++i) std::cout << i << " " << s.tested[i] << std::endl;
    return s.found ? 1 : 0;
}
