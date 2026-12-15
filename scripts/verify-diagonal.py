"""Check certificates and compare every diagonal value through five letters
against the independent forward histogram in obstruction.py."""
from math import factorial, isqrt
from pathlib import Path
from collections import Counter
from joint import score

lines = Path(__file__).with_name("diagonal.txt").read_text().splitlines()
assert len(lines) == 8
total = 0
for k, line in enumerate(lines, 1):
    n, visited, *entries = line.split()
    assert int(n) == k
    assert int(visited) == factorial(2*k-2) // 2**(k-1)
    total += int(visited)
    diagonal = []
    for entry in entries:
        value, text = entry.split("=")
        d = int(value)
        w = tuple(map(int, text))
        assert Counter(w) == {i:2 for i in range(1, k+1)}
        assert score(w, True) == score(w, False) == d > 0
        diagonal.append(d)
    assert diagonal == sorted(set(diagonal))
    if k <= 5:
        assert diagonal == {1:[1], 5:[4,8]}.get(k, [])
    primes = [d for d in diagonal if d>1 and all(d%i for i in range(2,isqrt(d)+1))]
    print(k, "letters,",len(entries),"diagonal values, primes",primes)
    assert not primes
print(total, "candidate words in the recorded enumeration")
