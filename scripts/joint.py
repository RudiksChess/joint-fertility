"""Build 2-uniform targets for the joint spectrum. Python 3.9+."""
import argparse
from collections import Counter
from functools import lru_cache


def tight(letters):
    """Each letter once, except that the least may be supplied twice."""
    if len(letters) <= 2:
        return tuple(letters)
    return (letters[-2],) + tight(letters[:-2]) + (letters[-1],)


def block(f, start):
    """A tight word with f binary decompositions. Return the next free label."""
    if f < 2:
        raise ValueError('binary count must be at least 2')
    # f even uses f-1 singletons, f odd uses f-2 letters with a doubled minimum.
    width = f-1 if f % 2 == 0 else f-2
    letters = list(range(start, start+width))
    if f % 2:
        letters.insert(0, start)
    return tight(letters), start+width


def target(r, p, b):
    if r == 2 and p >= 2 and b == 4:
        B, v = block(p, 3)
        return complete((2,1,2), B, v)
    if min(r, p) < 2 or b < r+4:
        raise ValueError('require r,p >= 2 and either b >= r+4 or (r,b)=(2,4)')
    R, z = block(b-r-2, 1)
    X, base = block(r, z+1)
    B, m = block(p, base)
    A = (z,) + R + (m,) + X + (m,)
    return complete(A, B, m+1)


def complete(A, B, v):
    missing = sorted(x for x,n in Counter(A+B).items() if n==1)
    if len(missing)%2 == 0:
        missing = [0,0] + missing
    C = tight(missing)
    n = v+1
    return A + (v,) + B + (v,) + C + (n,n)


def score(word, hare):
    """Count distinct preimages by inverse cuts, independently of the construction."""
    @lru_cache(None)
    def rec(i,j):
        if i == j:
            return 1
        m = word[j-1]
        if max(word[i:j]) != m:
            return 0
        positions = [t for t in range(i,j-1) if word[t]==m]
        lo = i if hare or not positions else positions[-1]+1
        hi = j-1 if not hare or not positions else positions[0]
        return sum(rec(i,k)*rec(k,j-1) for k in range(lo,hi+1))
    return rec(0,len(word))


def check(r,p,b):
    w = target(r,p,b)
    assert set(Counter(w).values()) == {2}
    actual = score(w,True),score(w,False)
    assert actual == (r*p,b), (r,p,b,w,actual)
    return w


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for x in ('r','p','b'):
        parser.add_argument(x,type=int)
    args = parser.parse_args()
    w = check(**vars(args))
    print('Target',*w)
    print('Hare',args.r*args.p,'Tortoise',args.b)
