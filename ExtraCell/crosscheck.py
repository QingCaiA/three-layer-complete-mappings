"""Reproducible independent checks. Only the standard library. No external solver."""
from itertools import permutations,product
from collections import Counter
from functools import lru_cache
from math import inf
from pathlib import Path
import json
from cell import Common, example, cyclic, diagonal, decide_counts, require, asymmetric, centers

def times(p,u,v):
    if u[0]==v[0]=='M':
        _,i,x,l=u
        _,j,y,m=v
        if l in p.H or j in p.D or (l,j) in p.E:
            return (i,m,p.mul[p.mul[x][p.Q.get((l,j),0)]][y])
    if u[0]=='T' and v[0]=='M':
        _,j,y,m=v
        w=p.L.get(j,(j,0))
        if w: return (w[0],m,p.mul[w[1]][y])
    if v[0]=='T' and u[0]=='M':
        _,i,x,l=u
        w=p.R.get(l,(l,0))
        if w: return (i,w[0],p.mul[x][w[1]])

def check(p,w,goals):
    require(set(w)==set(goals),"target mismatch")
    for s in (0,1):
        require(len({v[s] for v in w.values()})==len(w),"same resource twice")
    for t,(x,y) in w.items():
        require(times(p,x,y)==t,"incorrect multiplication")

def raw(p,I,J):
    """Recompute products on the two input copies. A fresh top or an anonymous
    external middle row/column is private and does not consume a finite bit.
    No Hall cut, pack choice, or count formula is used.
    """
    out=set(product(I,J,p.G))
    options={t:set() for t in out}
    hi=max([p.bound,*I,*J])+1
    pool=[('M',i,x,l) for i,x,l in product((*I,hi),p.G,(*J,hi))]+[('T',0,0,0)]
    bits={}
    def bit(s,x):
        if x[0]=='T' or x[1]==hi or x[3]==hi: return 0
        return 1<<bits.setdefault((s,x),len(bits))
    for x,y in product(pool,repeat=2):
        t=times(p,x,y)
        if t in out:
            options[t].add(bit(0,x)|bit(1,y))
    rows=[]
    for t in sorted(out):
        masks=options[t]
        rows.append(sorted((u for u in masks if not any(v!=u and u&v==v for v in masks)),
                           key=lambda u:(u.bit_count(),u)))
    @lru_cache(None)
    def solve(todo,used):
        if not todo: return True
        m=None
        for t in todo:
            live=[v for v in rows[t] if v&used==0]
            if not live: return False
            if m is None or len(live)<len(m):
                i,m=t,live
        rest=tuple(v for v in todo if v!=i)
        return any(solve(rest,used|v) for v in m)
    return solve(tuple(range(len(rows))),0)

def groupS3():
    L=list(permutations(range(3)))
    return tuple(tuple(L.index(tuple(p[q[x]] for x in range(3))) for q in L) for p in L)

def fixture(a,b,r,s,mode,mul):
    D,H=range(a),range(b)
    off=int(mode!='miss')
    E=[] if mode=='cross' else [(b,a)]
    n=len(mul)
    inv=[next(y for y in range(n) if mul[x][y]==0) for x in range(n)]
    x,y=a+off+r,b+off+s
    A={i:x for i in range(a+off,x)}
    B={i:y for i in range(b+off,y)}
    def col(i):return (i+2)%n if i<=x else 0
    def row(i):return (3*i+1)%n if i<=y else 0
    # Nontrivial multipliers via row and column rescaling. Outside the named
    # square each supported pair has label 0 because the two axes have weight 0.
    def C(i):return 0 if i<a else col(i)
    def R(i):return 0 if i<b else row(i)
    Q={(l,j):mul[R(l)][C(j)]
       for l,j in product(range(y+1),range(x+1))}
    return Common(D,H,E,{i:(v,mul[inv[C(v)]][C(i)]) for i,v in A.items()},
                  {i:(v,mul[R(i)][inv[R(v)]]) for i,v in B.items()},mul,Q)

def model_tests():
    result=[]
    for n,c in [(4,None),(4,1),(5,1),(5,2)]:
        p=example(n,c)
        w=p.one()
        generic=p.patch()
        k=max(n,5)
        ans=raw(p,range(k+1),range(k+1))
        require(ans==(w is not None)==(generic is not None)==((n,c) in [(4,1),(5,2)]),"flip")
        if w is not None:
            check(p,generic,product(p.I,p.J,p.G))
            w=p.enlarge(w,k)
            check(p,w,product(range(k+1),range(k+1),p.G))
        result.append(dict(n=n,cell=c,I=p.I,J=p.J,verdict=ans,
                           full=None if w is None else [[t,*w[t]] for t in sorted(w)]))
    # The six exceptional goals and the two changes in the pre-existing example.
    p=example(4,1)
    pinned={(0,0):(('M',0,0,1),('M',1,0,0)),
            (2,0):('R',0),(0,2):('R',2),(2,2):('L',2),(0,3):('L',0),(2,3):('R',3),
            (1,0):('L',1),(0,1):('R',1)}
    w={}
    for k,(i,m) in enumerate(product(range(6),repeat=2)):
        t=(i,m,0)
        v=pinned.get((i,m))
        if v is None:
            self=('M',i,0,m)
            top=('T',0,k,0)
            w[t]=(top,self) if i not in (0,2) else (self,top)
        elif v[0]=='L':w[t]=('M',i,0,0),('M',6+k,0,m)
        elif v[0]=='R':w[t]=('M',i,0,6+k),('M',0,0,m)
        else:w[t]=v
    check(p,w,product(range(6),range(6),[0]))
    return dict(variants=result,parent_rebuilt=[[t,*v] for t,v in sorted(w.items())])

def finite_suite():
    seen=Counter()
    for a,b,r,s,c in product(range(1,4),range(1,4),range(6),range(6),('cross','hit','miss')):
        if c=='miss' and (not r or not s): continue
        for m in [cyclic(1),cyclic(2),cyclic(3),groupS3()]:
            p=fixture(a,b,r,s,c,m)
            w=p.one()
            if w:
                check(p,w,product(p.I,p.J,p.G))
                seen["full_witness"]+=1
                if len(m)==6: seen["S3_witness"]+=1
                if a*b<r*s: seen["strict_gain"]+=1
            else: seen["formula_no"]+=1
            if len(m)==1 and len(p.I)*len(p.J)<=13:
                expect=raw(p,p.I,p.J)
                require(expect==(w is not None)==(p.patch() is not None),"direct raw")
                seen["raw1"]+=1
            elif len(m)==2 and len(p.I)*len(p.J)<=6:
                require(raw(p,p.I,p.J)==(w is not None)==(p.patch() is not None),"raw2")
                seen["raw2"]+=1
    for n in range(1,101):
        t=diagonal(cyclic(n))
        require(len({x for x,y,g,c in t})==len({y for x,y,g,c in t})==
                len({(g,c) for x,y,g,c in t})==n,"diagonal")
        seen["cyclic_diagonals"]+=1
    return dict(seen)

def two_cells():
    rows=[]
    for j in (1,2):
        p=Common([0],[0],[(1,1),(2,j)],{3:(6,0)},{l:(6,0) for l in (3,4,5)})
        w=p.patch()
        full=raw(p,p.I,p.J)
        require(full==(w is not None)==(j==2),"two hit cells")
        if w is not None:
            check(p,w,product(p.I,p.J,p.G))
        rows.append(dict(E=p.E,I=p.I,J=p.J,CM=full,witness=None if w is None
            else [[t,*w[t]] for t in sorted(w)]))
    return rows

def all_small():
    # On 1,2,3 take every idempotent transformation. Outside: identity.
    # Independently generate compatible 3 by 3 exceptional graphs.
    R=range(1,4)
    maps=[dict(zip(R,f)) for f in product(R,repeat=3) if all(f[x-1]==x for x in f)]
    stats=Counter()
    cases=Counter()
    for a,b in product(maps,repeat=2):
        edges=list(product(R,repeat=2))
        for mask in range(512):
            E={e for k,e in enumerate(edges) if mask>>k&1}
            stats['examined']+=1
            if not all(((i,a[j]) in E)==((b[i],j) in E) for i,j in edges):continue
            p=Common([0],[0],E,{i:(j,0) for i,j in a.items()},{i:(j,0) for i,j in b.items()})
            value=raw(p,p.I,p.J)
            w=p.patch()
            require(value==(w is not None),"general patch mismatch")
            if len(E)<=1:require(value==(p.one() is not None),"one mismatch")
            if w is not None: check(p,w,product(p.I,p.J,p.G))
            stats['eligible']+=1
            cases[str(len(E))+' cells / '+str(value)]+=1
            if any((l in p.V)!=(j in p.U) for l,j in E):stats['mixed']+=1
    return dict(stats=stats,by_size=dict(sorted(cases.items())))

def limits():
    reject=[]
    for f in (lambda:Common([0],[0],[(1,1)],{2:(1,0)},{}),
              lambda:Common([0],[0],[],{1:(2,0),2:(3,0)},{}),
              lambda:Common([0],[0],[],{1:None},{}),
              lambda:Common([0],[0],[],{1:(2,0)},{},cyclic(2),{(0,2):1}),
              lambda:decide_counts(1,1,1,1,'miss',right_infinite=False)):
        try:f()
        except ValueError as e:reject.append(str(e))
    require(len(reject)==5,"bad parameter accepted")
    pairs=[]
    for r,s in [(0,inf),(inf,0),(inf,inf),(inf,1),(1,inf),(10**40,1),(2,2),(1,3)]:
        for mode in ('miss','cross','hit'):
            if mode=="miss" and min(r,s)==0:continue
            got=decide_counts(1,1,r,s,mode)
            pairs.append([str(r),str(s),mode,got])
            if max(r,s)==inf:require(got==(min(r,s)==0),"infinite limit")
    require(not decide_counts(1,1,0,inf,'cross',right_infinite=False),"finite image")
    return dict(rejected=reject,boundaries=pairs)
if __name__=="__main__":
    print(json.dumps(dict(original=model_tests(),limits=limits(),fixtures=finite_suite(),
                        patches=all_small(),two_cells=two_cells()),indent=2))
