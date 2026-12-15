// Exhaustion by targets. For H>0 both copies of the maximum are final.
// Recompute only intervals ending at the newly appended letter.
// Counts fit in 64 bits since each is at most Catalan(16).
#include "interval.hpp"
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>

struct Search : Counts {
    int n, used[limit+1]{};
    Count inspected = 0;
    std::map<Count, std::string> witnesses;
    explicit Search(int size): n(size) {}

    void visit(int j) {
        if (j == 2*n-2) {
            ++inspected;
            append(j,n);
            // The second tortoise maximum in the target adds no choices.
            if (t[0][j+1]==0) return;
            append(j+1,n);
            Count a=h[0][j+2];
            if (a && a==t[0][j+2] && !witnesses.count(a)) {
                std::string s;
                for (int i=0; i<2*n; ++i) s+=char('0'+w[i]);
                witnesses[a]=s;
            }
            return;
        }
        for (int x=1; x<n; ++x) if (used[x]<2) {
            ++used[x]; append(j,x); visit(j+1); --used[x];
        }
    }

    void report() {
        visit(0);
        Count expected=1;
        for (int i=1;i<n;++i) expected*=i*(2*i-1);
        if (expected!=inspected) throw std::logic_error("incomplete search");
        std::cout << n << " " << inspected;
        for (const auto& [d,s]: witnesses) std::cout << " " << d << "=" << s;
        std::cout << std::endl;
    }
};

int main(int argc, char** argv) {
    int bound = argc==1 ? 7 : std::stoi(argv[1]);
    if (bound<1 || bound>limit) return 2;
    for (int n=1;n<=bound;++n) Search(n).report();
}
