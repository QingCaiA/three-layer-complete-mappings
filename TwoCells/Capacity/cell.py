"""Complete mappings of three-layer models. Python 3.11+, standard library.
Indices start at 0. M(i,x,m) is ('M',i,x,m). Target key is (i,m,g).
Use decide_counts only after the model hypotheses have been verified.
The Common interface checks cofinite identity models with finitely supported data.
"""
from itertools import product
from math import inf
from collections import Counter, deque

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def natural(x):
    return type(x) is int and x>=0

def decide_counts(a,b,r,s,kind,*,left_infinite=True,right_infinite=True):
    """Uniform index actions. r,s count noncentral misses. math.inf is allowed."""
    require(all(natural(i) and i for i in (a,b)), "positive widths")
    require(all(natural(i) or i==inf for i in (r,s)), "invalid omission counts")
    require(kind in ("cross","hit","miss"), "unknown cell type")
    require(kind!="miss" or min(r,s)>=1, "a missed cell requires two missed endpoints")
    require(isinstance(left_infinite,bool) and isinstance(right_infinite,bool), "image flags")
    require((left_infinite or r==inf) and (right_infinite or s==inf), "inconsistent images")
    if not (left_infinite and right_infinite):
        return False
    if not min(r,s):
        return True
    if max(r,s)==inf:
        return False
    bonus = dict(cross=0,hit=min(a,b),miss=min(a+r,b+s))[kind]
    return r*s <= a*b+bonus

def asymmetric(a,b,r,s,n,counts):
    """J missed, L hit, both total images infinite. Paper result.
    counts[d] = number of top triples sending J to d. Values may be capped at s*n.
    For the other orientation swap a,b and r,s before calling.
    """
    require(len(counts)==a and all(i==inf or natural(i) for i in counts), "top counts")
    require(all(natural(x) and x for x in (a,b,n)) and (natural(r) or r==inf)
            and r>=1 and (natural(s) or s==inf), "parameters")
    if s==0: return True
    if r==inf: return False
    if s==inf: return r==1
    delta=max(0,r*s-a*b)
    return delta<=b+s and delta*n<=r*n+sum(min(s*n,n+t) for t in counts)

def cyclic(n):
    return tuple(tuple((x+y)%n for y in range(n)) for x in range(n))

def diagonal(mul):
    """Grow a permutation with product multiplicity at most two by single exchanges."""
    f={}
    for x in range(len(mul)):
        counts=Counter(mul[i][j] for i,j in f.items())
        inv={j:i for i,j in f.items()}
        y=next(z for z in range(len(mul)) if z not in inv)
        for j in range(len(mul)):
            if counts[mul[x][j]]: continue
            if j in inv:
                if counts[mul[inv[j]][y]]>=2: continue
                f[inv[j]]=y
            f[x]=j
            break
        else: raise ArithmeticError("weak diagonal failed")
    seen=set()
    rows=[]
    for x,y in f.items():
        g=mul[x][y]
        rows.append((x,y,g,int(g in seen)))
        seen.add(g)
    return rows

def centers(goals,H,D,G):
    """Augmentation. On failure return a deficient target subset, not a global verdict."""
    owner={}
    assigned={}
    def slots(t):
        i,m,_=t
        for h in H:
            for x in G: yield (0,i,h,x)
        for d in D:
            for x in G: yield (1,m,d,x)
    for root in sorted(goals):
        seen={root}
        queue=deque([root])
        via={}
        free=None
        while queue and free is None:
            t=queue.popleft()
            for s in slots(t):
                if s in via: continue
                via[s]=t
                if s not in owner:
                    free=s
                    break
                v=owner[s]
                if v not in seen:
                    seen.add(v)
                    queue.append(v)
        if free is None:
            return None,seen
        while free is not None:
            t=via[free]
            owner[free]=t
            assigned[t],free=free,assigned.get(t)
    return assigned,set()

def mid(i,x,m): return ('M',i,x,m)
def top(i): return ('T',i,0,0)

class Common:
    """Finite input. L and R map an index to (image, multiplier) or None for undefined.
    Unspecified maps fix the index with identity multiplier. Identity is 0.
    q keys are (row,column) with default label 0. B can be any finite nonempty bottom.
    """
    def __init__(self,D,H,extra,L,R,mul=((0,),),q=None):
        self.D,self.H,self.E=map(lambda x:tuple(sorted(set(x))),(D,H,extra))
        self.L,self.R,self.Q=dict(L),dict(R),dict(q or {})
        self.mul=tuple(tuple(row) for row in mul)
        self.G=G=range(len(self.mul))
        m=self.times
        require(self.D and self.H and G, "empty axis or group")
        require(all(len(row)==len(G) and all(natural(x) and x in G for x in row)
                    for row in self.mul), "multiplication table")
        require(all(m(0,x)==m(x,0)==x and any(m(x,y)==m(y,x)==0 for y in G) for x in G)
            and all(m(x,m(y,z))==m(m(x,y),z) for x,y,z in product(G,repeat=3)), "group")
        names=set((*self.D,*self.H,*L,*R))
        for l,j in (*self.E,*self.Q): names.update((l,j))
        require(all(l not in self.H and j not in self.D for l,j in self.E), "cell in cross")
        require(all(natural(v) and v in G for v in self.Q.values()), "sandwich label")
        for v in (*L.values(),*R.values()):
            if v is not None:
                require(isinstance(v,tuple) and len(v)==2 and natural(v[1]) and v[1] in G,
                        "action rule")
                names.add(v[0])
        require(all(natural(x) for x in names),"index")
        self.bound=max(names)
        names.add(self.bound+1)  # outside every named coordinate, exceptions and outputs
        for i in names:
            for a in (self.left,self.right):
                val=a(i)
                require(val is None or a(val[0])==(val[0],0),"idempotence or multiplier")
        for l,j in product(names,repeat=2):
            v,w=self.left(j),self.right(l)
            ok=bool(v and self.support(l,v[0]))
            require(ok==bool(w and self.support(w[0],j)),"link")
            if ok: require(m(self.q(l,v[0]),v[1])==m(w[1],self.q(w[0],j)), "label equation")
        self.U=names-set(self.D)-{v[0] for i in names if (v:=self.left(i))}
        self.V=names-set(self.H)-{v[0] for i in names if (v:=self.right(i))}
        self.X=sorted(self.U.union(self.D))
        self.Y=sorted(self.V.union(self.H))
        self.I=sorted(set(self.X)|{j for l,j in self.E})
        self.J=sorted(set(self.Y)|{l for l,j in self.E})
        self.inv=[next(y for y in G if m(x,y)==0) for x in G]
    def times(self,x,y): return self.mul[x][y]
    def left(self,j): return self.L.get(j,(j,0))
    def right(self,l): return self.R.get(l,(l,0))
    def q(self,l,j): return self.Q.get((l,j),0)
    def support(self,l,j): return l in self.H or j in self.D or (l,j) in self.E
    def multiply(self,x,y):
        m=self.times
        if x[0]==y[0]=='M' and self.support(x[3],y[1]):
            return x[1],y[3],m(m(x[2],self.q(x[3],y[1])),y[2])
        if x[0]=='T' and y[0]=='M' and (v:=self.left(y[1])):
            return v[0],y[3],m(v[1],y[2])
        if x[0]=='M' and y[0]=='T' and (v:=self.right(x[3])):
            return x[1],v[0],m(x[2],v[1])
    def one(self):
        """Return a real witness by the closed formula, or None if impossible."""
        require(len(self.E)<=1,"use patch for more than one cell")
        kind="cross"
        if self.E:
            l,j=self.E[0]
            require((l in self.V)==(j in self.U),"unsynchronized endpoints")
            kind="miss" if j in self.U else "hit"
        a,b,r,s=len(self.D),len(self.H),len(self.U),len(self.V)
        if not decide_counts(a,b,r,s,kind): return None
        deals={}
        for t in range(max(0,r*s-a*b)):
            for x,y,g,c in diagonal(self.mul):
                i,m=self.X[t],self.Y[(t+c)%len(self.Y)]
                deals[i,m,g]=(mid(i,self.times(x,self.inv[self.q(l,j)]),l),mid(j,y,m))
        require(len(deals)==max(0,r*s-a*b)*len(self.G),"multiplicity")
        witness,_,_=self.finish(deals)
        require(witness is not None,"construction")
        return witness
    def finish(self,deals):
        A={x for x,y in deals.values()}
        B={y for x,y in deals.values()}
        require(len(A)==len(B)==len(deals),"endpoint reuse")
        full=set(product(self.I,self.J,self.G))
        require(set(deals)<=full,"outside core")
        chosen=dict(deals)
        hard=[]
        for n,t in enumerate(sorted(full-set(deals))):
            i,m,g=t
            left=next((mid(i,x,l) for l,x in product(self.J,self.G)
                if l not in self.H and mid(i,x,l) not in A and (v:=self.right(l))
                and v[0]==m and self.times(x,v[1])==g),None)
            if left is not None:
                chosen[t]=left,top(n)
                continue
            right=next((mid(j,y,m) for j,y in product(self.I,self.G)
                if j not in self.D and mid(j,y,m) not in B and (v:=self.left(j))
                and v[0]==i and self.times(v[1],y)==g),None)
            if right is not None: chosen[t]=top(n),right
            else: hard.append(t)
        assign,cut=centers(hard,self.H,self.D,self.G)
        if assign is None:
            return None,cut,(A,B)
        for n,(t,(side,_,v,x)) in enumerate(assign.items(),self.bound+1):
            i,m,g=t
            if side==0:
                y=self.times(self.inv[self.times(x,self.q(v,n))],g)
                chosen[t]=mid(i,x,v),mid(n,y,m)
            else:
                l=self.times(g,self.inv[self.times(self.q(n,v),x)])
                chosen[t]=mid(i,l,n),mid(v,x,m)
        self.check(chosen,full)
        return chosen,set(),(A,B)
    def patch(self):
        """Search only genuine noncentral MM products. Branch on an unsatisfied Hall set."""
        visited=set()
        def visit(deals):
            key=frozenset(deals.items())
            if key in visited: return None
            visited.add(key)
            w,cut,(A,B)=self.finish(deals)
            if w is not None: return w
            for t in sorted(cut):
                i,m,g=t
                for (l,j),x in product(self.E,self.G):
                    y=self.times(self.inv[self.times(x,self.q(l,j))],g)
                    u,v=mid(i,x,l),mid(j,y,m)
                    if u in A or v in B: continue
                    w=visit({**deals,t:(u,v)})
                    if w is not None: return w
            return None
        return visit({})
    def check(self,w,goals):
        require(set(w)==set(goals) and all(self.multiply(x,y)==t for t,(x,y) in w.items()),
                "incorrect products")
        require(len({x for x,y in w.values()})==len({y for x,y in w.values()})==len(w),
                "duplicate inputs")
    def enlarge(self,w,n):
        """Include the square 0..n. Fresh coordinates are picked outside the square."""
        require(n>=self.bound, "square misses named coordinates")
        bump=1+max([n]+[z for pair in w.values() for token in pair for z in token[1:]])
        out={}
        for t,pair in w.items():
            out[t]=tuple((a,z+bump if a=='M' and z>self.bound else z,h,
                         m+bump if a=='M' and m>self.bound else m) for a,z,h,m in pair)
        full=set(product(range(n+1),range(n+1),self.G))
        for pos,t in enumerate(sorted(full-set(w)),bump):
            i,m,g=t
            if i not in self.I: out[t]=top(pos),mid(i,g,m)
            else: out[t]=mid(i,g,m),top(pos)
        self.check(out,full)
        return out

def example(n,c):
    return Common([0],[0],[] if c is None else [(c,c)],{2:(n,0)},
                  {l:(n,0) for l in range(2,n)})
if __name__=="__main__":
    for n,c in [(4,None),(4,1),(5,1),(5,2)]:
        p=example(n,c)
        w=p.one()
        print("fold",n,"cell",c,"CM",w is not None,"core",len(p.I),len(p.J))
        if w:
            for t,v in sorted(w.items()):print(t,v)
