"""Independent finite checks. Run after lake update to obtain the pinned dependency."""
import sys
from pathlib import Path
from collections import Counter
from joint import check, score
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'.lake/packages/uniform_fertility/scripts'))
from witness import inverse, pass_once


def verify(w, expected):
    assert set(Counter(w).values()) == {2}
    for mode, f in zip(('hare','tortoise'),expected):
        assert score(w,mode=='hare') == f
        pre = list(inverse(mode,w))
        assert len(set(pre)) == len(pre) == f
        assert all(pass_once(mode,v) == w for v in pre)


if __name__ == '__main__':
    verify(tuple(map(int,'2124143355')), (4,4))
    for p in range(2,22):
        verify(check(2,p,4), (2*p,4))
    n = 0
    for r in range(2,13):
        for p in range(2,13):
            for b in range(r+4,r+20):
                w = check(r,p,b)
                if max(r,p) <= 5 and b <= r+7:
                    verify(w,(r*p,b))
                n += 1
    print(n,'main triples, 20 additional low-row triples, 85 full fiber checks')
