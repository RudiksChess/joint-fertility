"""Check the count at each depth without running the prefix search.
For a prefix of length k on r ranks, exactly k-r ranks occur twice.
The last rank may be fresh, or the old maximum if used only once.
"""
from math import comb, factorial
from pathlib import Path

def candidates(k):
    total = 0
    for r in range((k+1)//2,k+1):
        d = k-r
        choices = comb(r,d) + (comb(r-1,d) if r else 0)
        total += factorial(k)*choices//(2**d)
    return total

expected = [candidates(k) for k in range(12)]
rows = Path(__file__).with_name('middle.txt').read_text().splitlines()
assert rows == [f"{i} {count}" for i,count in enumerate(expected,1)]
print(sum(expected), "normalized blocks ending in a maximum through length 12")
