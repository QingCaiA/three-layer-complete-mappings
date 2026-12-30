"""Independent small frame tests. Imports the byte-identical T2-CELL implementation."""
from itertools import product,permutations
import json
from cell import Common,cyclic,require
from capacity import answer,construct,family,bounds
def symmetric():
    e=list(permutations(range(3)))
    return [[e.index(tuple(i[k] for k in j)) for j in e] for i in e]
def opposite(M):
    inv=M.inv
    def rev(L):return {x:None if y is None else (y[0],inv[y[1]]) for x,y in L.items()}
    return Common(M.H,M.D,[(j,l) for l,j in M.E],rev(M.R),rev(M.L),M.mul,
                  {(j,l):inv[y] for (l,j),y in M.Q.items()})

def examples(a,b,r,s,mul):
    # Endpoint symbols with index < r or < s are omissions, the others fixed.
    A=[a+i for i in range(r,min(r+2,r+3))];B=[b+s,b+s+1]
    u=list(range(a,a+min(2,r)));v=list(range(b,b+min(2,s)))
    L={i:(a+r+3,0) for i in range(a,a+r)}
    R={i:(b+s+3,0) for i in range(b,b+s)}
    for jj in [A,A[:1]+u[:1],u]:
        if len(jj)!=2:continue
        ll=B if jj==A else (v if jj==u else B[:1]+v[:1])
        if len(ll)==2:yield Common(range(a),range(b),list(zip(ll,jj)),L,R,mul)
    yield Common(range(a),range(b),[(l,A[0]) for l in B],L,R,mul)
    if len(v)==2 and u:yield Common(range(a),range(b),[(l,u[0]) for l in v],L,R,mul)
    if v:
        T={**R,v[0]:(B[0],0)}
        yield Common(range(a),range(b),[(B[0],A[0]),(v[0],A[0])],L,T,mul)

def main():
    stats=dict(total=0,success=0,rejected=0,spare=0,checked_old_search=0,labels=0)
    def check(M,deep=False):
        h=answer(M)
        w=construct(M)
        require((w is not None)==h['yes'],'verdict')
        stats['total']+=1
        stats['success' if w is not None else 'rejected']+=1
        stats['spare']+=int(h.get('spare',False))
        if len(M.G)>1:stats['labels']+=1
        if w is not None:
            M.check(w,product(M.I,M.J,M.G))
        if deep:
            b=M.patch()
            require((b is not None)==h['yes'],'old patch disagrees')
            stats['checked_old_search']+=1
        return w
    groups=[cyclic(1),cyclic(2),cyclic(3),symmetric()]
    for a,b,r,s in product(range(1,4),range(1,4),range(6),range(6)):
        for M in examples(a,b,r,s,groups[0]):
            deep=a==b==1 and r+s<=4
            for T in [M,opposite(M)]:check(T,deep)
    for i,mul in enumerate(groups[1:]):
        for a,b,r,s in [(1,1,1,3),(2,1,2,4),(3,2,3,5),(1,2,5,2),(1,3,2,5),(3,3,4,5),(2,2,3,5)]:
            for M in examples(a,b,r,s,mul):
                check(M);check(opposite(M))
        for a in range(2,6):
            for n in (2*a+4,2*a+5,2*a+6):
                M=family(a,n,mul,{(2,a+1):1,(1,a):len(mul)-1})
                w=check(M);check(opposite(M))
                require((w is not None)==(n<=2*a+5),'threshold')
    regress=[]
    for j in (1,2):
        M=Common([0],[0],[(1,1),(2,j)],{3:(6,0)},{i:(6,0) for i in range(3,6)})
        require((check(M,True) is not None)==(j==2),'parent regression')
        regress.append(answer(M))
    sample=family(2,9,symmetric(),{(2,3):2,(1,2):5})
    w=check(sample)
    return dict(stats=stats,regressions=regress,noncommutative=dict(a=2,n=9,group=sample.mul,
        labels=[[l,j,x] for (l,j),x in sample.Q.items()],parameters=answer(sample),
        pairs=[[t,u,v] for t,(u,v) in sorted(w.items())]))
if __name__=='__main__':print(json.dumps(main(),indent=1))

