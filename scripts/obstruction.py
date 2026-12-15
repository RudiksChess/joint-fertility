"""Exhaustive forward histograms for bounded multiplicity; no inverse cuts used."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'.lake/packages/uniform_fertility/scripts'))
from witness import pass_once


def generate(c):
    if not any(c):
        yield ()
    else:
        for i, x in enumerate(c):
            if x:
                for tail in generate(c[:i]+(x-1,)+c[i+1:]):
                    yield (i+1,)+tail


def balance(w):
    return sum((x<y)-(x>y) for x,y in zip(w,w[1:]))


def check(c):
    h, t = Counter(), Counter()
    for w in generate(c):
        h[pass_once('hare',w)] += 1
        t[pass_once('tortoise',w)] += 1
    assert sum(h.values())==sum(t.values())
    for w in t:
        d=balance(w)
        assert d>=0 and (d or t[w]==1), (w,d,t[w])
        if d==0:
            assert all(balance(w[:j])<=0 for j in range(1,len(w)))
    for w in h:
        d=balance(w)
        assert h[w]!=1 or d<=0
        assert h[w]>3 or d<=1
        if len(c)>1 and c[-1]==2 and h[w]<=3:
            # The single-letter lower part in the general lemma is an exception.
            if len(w)>=4:
                assert d<=0 and (h[w]!=1 or d<0), (w,h[w],d)
        if len(c)>1 and min(c)==2 and h[w]<=3:
            assert (h[w]!=1 or not t[w]) and t[w]<=1
    if min(c)==2:
        diagonal=sorted({h[w] for w in h if h[w]==t[w]})
        print(len(c), 'symbols, positive diagonal values', diagonal)
        assert diagonal == {1:[1],5:[4,8]}.get(len(c),[])
    return sum(h.values())


if __name__=='__main__':
    total=sum(check(c) for n in range(1,9) for c in product((1,2),repeat=n) if sum(c)<=8)
    print(total,'normalized inputs with multiplicity at most two through length 8')
    print(check((2,)*5),'additional 2-uniform inputs with five symbols')
