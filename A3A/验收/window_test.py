"""Independent finite checks for the cofinite branch and the frequency example."""
from itertools import product, permutations
import json

def ensure(v, msg):
    if not v: raise ValueError(msg)

def window(k, r, s, size, more):
    # On nonnegative integers, collapse 1..r to r+1 and 1..s to s+1.
    # Over the cross all weights are the cyclic identity. The only deep
    # column and rich row are both zero. k is the inclusive cutoff.
    alpha=lambda j:r+1 if 1<=j<=r else j
    beta=lambda l:s+1 if 1<=l<=s else l
    I=range(k+1)
    G=range(size)
    cells=list(product(I,G,I))
    def compact(i,g,m):
        out=set()
        for j,y in product(I,G):
            if j==0 or (alpha(j)==i and y==g):
                out.add(frozenset({('R',j,y,m)}))
        for x,l in product(G,I):
            if l==0 or (beta(l)==m and x==g):
                out.add(frozenset({('L',i,x,l)}))
        for l,j,x,y in product(I,I,G,G):
            if (not l or not j) and (x+y)%size==g:
                out.add(frozenset({('L',i,x,l),('R',j,y,m)}))
        return out
    def physical(i,g,m):
        # Give this one target its own external row and column, both > k.
        # Distinct targets use disjoint external indices, so erase them.
        z=k+1+cells.index((i,g,m))
        out=set()
        for j in I:
            if alpha(j)==i: out.add(frozenset({('R',j,g,m)}))
        for l in I:
            if beta(l)==m: out.add(frozenset({('L',i,g,l)}))
        for l,j in product([*I,z],repeat=2):
            if l*j: continue
            for x in G:
                y=(g-x)%size
                c=set()
                if l<=k:c.add(('L',i,x,l))
                if j<=k:c.add(('R',j,y,m))
                out.add(frozenset(c))
        return out
    graph={}
    for z in cells:
        opts=compact(*z)
        ensure(opts==physical(*z),'external row or column mismatch')
        # In a cross every two-cell option contains an allowed singleton.
        singles={next(iter(o)) for o in opts if len(o)==1}
        ensure(all(o & singles for o in opts),'domination')
        graph[z]=sorted(singles)
    owner={}
    def augment(z, seen):
        for x in graph[z]:
            if x in seen:continue
            seen.add(x)
            if x not in owner or augment(owner[x],seen):
                owner[x]=z
                return True
        return False
    matched=sum(augment(z,set()) for z in cells)
    ensure(len(owner)==matched==len(set(owner.values())),'collision')
    ensure(all(x in graph[z] for x,z in owner.items()),'illegal slot')
    if more:
        # Independent search over all actual options on the smallest boxes.
        table=sorted([sorted(physical(*z),key=lambda o:(len(o),sorted(o))) for z in cells],key=len)
        def exact(a,used):
            if a==len(table):return True
            return any(not (w & used) and exact(a+1,used|w) for w in table[a])
        ensure(exact(0,set())==(matched==len(cells)),'full search')
    return len(cells),matched

def frequency():
    # Four maps occur for either family. For some rows one of the two
    # suffix types occurs only once. Class multiplicities are supplied
    # analytically, not inferred by extrapolating a finite sample.
    rows=[0,1]
    suffixes=[False,True]
    def actions(r,p):
        a=tuple(r if j<2 or p and j<4 else max(4,j) for j in range(6))
        b=tuple(0 if l==0 else 1 if p else 2 for l in range(6))
        return a,b
    def P(l,j):return l==0 or j<2 or l==1 and j<4
    for r,p in product(rows,suffixes):
        a,b=actions(r,p)
        for j,l in product(range(6),repeat=2):
            ensure(P(l,a[j])==P(b[l],j),'link')
        for s,t in product(rows,suffixes):
            u,v=actions(s,t)
            ensure((tuple(a[x] for x in u),tuple(v[x] for x in b))==actions(r,t),'rectangle')
    def count(repeat):
        maps=[actions(r,p)[0] for r,p in product(rows,suffixes) if repeat or (r,p)!=(0,True)]
        return sum(all(j<2 or any(a[j]==i for a in maps) for i,j in enumerate(perm))
                   for perm in permutations(range(5)))
    ensure(count(True)>0 and count(False)==0,'frequency')
    return dict(maps=4,full_permutations=count(True),rare_removed_permutations=count(False))

def main():
    cases=[]
    for r,s,size in product(range(4),range(4),range(1,4)):
        # k=max(r,s) is valid: all strictly larger indices are fixed.
        k=max(r,s)
        a,b=window(k,r,s,size,k<=1 and size==1)
        c,d=window(k+1,r,s,size,False)
        ensure((a==b)==(c==d),'cutoff')
        cases.append(dict(r=r,s=s,group=size,targets=a,matched=b,larger_targets=c,larger_matched=d))
    print(json.dumps(dict(frequency=frequency(),cases=cases,accepted=sum(t['targets']==t['matched'] for t in cases)),
                     sort_keys=True,indent=2))

if __name__=='__main__':
    main()
