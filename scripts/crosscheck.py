"""Compare the C++ counts with histograms from direct stack simulations."""
from collections import Counter
from itertools import product
import subprocess
import sys
from obstruction import generate, pass_once


def rank(w):
    labels = {x:i+1 for i,x in enumerate(sorted(set(w)))}
    return tuple(labels[x] for x in w)


def targets():
    for r in range(1,8):
        for multiplicity in product((1,2),repeat=r):
            if sum(multiplicity)>7:
                continue
            h,t = Counter(),Counter()
            for w in generate(multiplicity):
                h[pass_once('hare',w)] += 1
                t[pass_once('tortoise',w)] += 1
            for w in generate(multiplicity):
                yield w,h[w],t[w]


if __name__ == '__main__':
    words = list(targets())
    data = ''.join(''.join(map(str,w))+'\n' for w,_,_ in words)
    output = subprocess.run([sys.argv[1]], input=data, capture_output=True,
                            text=True, check=True).stdout.splitlines()
    assert len(output) == len(words) == 39502
    scores = {():1}
    scores.update({w:h for w,h,_ in words})
    for (w,h,t),line in zip(words,output):
        d = sum(scores[rank(w[:i])]*scores[rank(w[i:])] for i in range(len(w)+1))
        assert list(map(int,line.split())) == [h,t,d], (w,h,t,d,line)
    print(len(words), "targets agree on H, T and D_H through length 7")
