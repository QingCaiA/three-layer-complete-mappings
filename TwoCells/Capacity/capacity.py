"""Closed criterion and labelled construction under the assumptions in 研究结论.md."""
from math import inf
from cell import Common,diagonal,mid,require,natural

def bounds(a,b,r,s,E,U=(),V=(),*,both_infinite=True):
    """U,V need only indicate missed endpoints of E. r,s count ALL noncentral misses.
    Validated common law assumed. Every edge has the form (sandwich row, sandwich column).
    """
    E=tuple(E);U=set(U);V=set(V)
    require(len(E)==2 and len(set(E))==2,"two distinct cells required")
    require(all(natural(i) and i>0 for i in (a,b)) and all(natural(i) or i==inf for i in (r,s)), "widths")
    if not both_infinite:return dict(yes=False,reason="finite total image")
    if min(r,s)==0:return dict(yes=True,reason="empty noncentral omission set")
    if max(r,s)==inf:return dict(yes=False,reason="infinite omissions against a nonempty side")
    p,q=a+r,b+s
    L={l:p if l in V else a for l,j in E}
    R={j:q if j in U else b for l,j in E}
    k=max(0,r*s-a*b)
    both=[(l in V,j in U) for l,j in E]
    mixed=(True,True) in both and (False,False) in both
    direct=sum(min(L[l],R[j]) for l,j in E)
    tests=[sum(L.values()),sum(R.values())]
    if mixed:tests.extend([p+b+1,q+a+1])
    gain=min(tests)
    return dict(yes=k<=gain,deficit=k,left=tests[0],right=tests[1],cross=tests[2:],
                gain=gain,direct=min(direct,*tests[:2]),spare=k>direct and k<=gain)

def answer(M):
    return bounds(len(M.D),len(M.H),len(M.U),len(M.V),M.E,M.U,M.V)

def construct(M):
    """Return all actual pairs on the natural frame, or None. No preset pair search."""
    h=answer(M)
    if not h['yes']:return None
    k=h.get('deficit',0)
    if k==0:
        solution=M.finish({})[0]
        require(solution is not None,'zero deficit')
        return solution
    flip=len(M.X)>len(M.Y)
    X,Y,E,a,b=M.X,M.Y,M.E,len(M.D),len(M.H)
    if flip:X,Y,E,a,b=Y,X,[(j,l) for l,j in E],b,a
    p,q=len(X),len(Y)
    def cap(e):
        l,j=e
        return min(p if l in Y else a,q if j in X else b)
    def arrange():
        if h['spare']:
            l,j=next(e for e in E if e[0] in Y)
            m,n=next(e for e in E if e[0] not in Y)
            require(k==p+b+1 and a>b and q>p and q>=b+4,"mixed branch")
            for t in range(p):
                for x,y,g,c in diag:
                    pos=b+1+(t+c)%p if k<=q else (t+1+c)%q
                    yield X[t],Y[pos],l,j,x,y,g
            for t in range(b+1):
                for x,y,g,c in diag:
                    yield X[t+1],Y[(t+c)%(b+1)],m,n,x,y,g
            for x,y,g,c in diag:yield n,Y[c],l,j,x,y,g
            return
        # A shared endpoint adds a total budget. Fill the larger individual capacity first.
        e1,e2=sorted(E,key=cap,reverse=True)
        u=min(k,cap(e1))
        for t in range(k):
            l,j=e1 if t<u else e2
            i=t if k<=p or t<u else t-u+int(k<=q and u+1==q)
            base=t if k<=q or t<u else (t-u+2)%q
            for x,y,g,c in diag:
                yield X[i],Y[(base+c)%q],l,j,x,y,g
    diag=diagonal(M.mul)
    deals={}
    for i,t,l,j,x,y,g in arrange():
        label=M.inv[M.q(j,l)] if flip else M.q(l,j)
        x=M.times(x,M.inv[label])
        if flip:
            i,t,l,j,x,y,g=t,i,j,l,M.inv[y],M.inv[x],M.inv[g]
        u,v=mid(i,x,l),mid(j,y,t)
        require((i,t,g) not in deals and M.multiply(u,v)==(i,t,g),"target or product")
        deals[i,t,g]=u,v
    require(len(deals)==(k+int(h['spare']))*len(M.G),"count")
    solution=M.finish(deals)[0]
    require(solution is not None,"residual capacity")
    return solution

def family(a,n,mul=((0,),),labels=None):
    require(a>=2 and n>=a+2,"threshold family parameters")
    return Common(range(a),[0],[(2,a+1),(1,a)],{a+1:(a+2,0)},
                  {l:(n,0) for l in range(2,n)},mul,labels)
if __name__=="__main__":
    for n in [9,10]:
        M=family(2,n)
        w=construct(M)
        print("a=2, n=",n,answer(M),"actual pairs",len(w) if w else 0)

