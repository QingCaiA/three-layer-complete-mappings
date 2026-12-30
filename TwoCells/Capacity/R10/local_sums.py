"""Recompute the two local sum sets in M2(F5) from independent input tables."""
import json
from pathlib import Path
here=Path(__file__).resolve().parent
def read(n):return json.loads((here/n).read_text('utf-8-sig'))
def add(x,y):
    return sum(((x//m+y//m)%5)*m for m in (1,5,25,125))
def values(n):
    f=read(n)
    a=[add(i,b) for i,b in enumerate(f['F'])]
    assert a==f['S'] and len(a)==625
    return a
a,b=values('witness.json'),values('alternative.json')
A=set(read('obstacle.json')['rows'])
assert len(A)==56 and set(a)==set(b) and len(set(a))==597
assert all(a[i]==b[i] for i in set(range(625))-A)
U={a[i] for i in A}
V={b[i] for i in A}
assert len(U)==28 and len(V)==32 and U<V and V-U=={497,359,547,283}
assert V-U <= {a[i] for i in range(625) if i not in A}
print('PASS',len(U),len(V),sorted(V-U),len(set(a)))
