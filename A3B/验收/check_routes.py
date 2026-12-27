"""Independent finite prefixes, S3 multiplication, opposite products, and slot deletion."""
from itertools import permutations,product
from collections import Counter
from hashlib import sha256
import json

def require(x):
    if not x:
        raise AssertionError("inconsistent finite check")

G = tuple(permutations(range(3)))
one = G[0]
def mul(x,y):
    return tuple(x[i] for i in y)
def inv(x):
    return tuple(x.index(i) for i in range(3))
def triple(x,q,y):
    return mul(mul(x,q),y)
def pack(u,v):
    return (u+v)*(u+v+1)//2+v
def unpack(t):
    n=0
    while (n+1)*(n+2)//2<=t:
        n+=1
    v=t-n*(n+1)//2
    return n-v,v

def turn(a):
    if a[0]=='T':
        return 'T',pack(*a[2:]),*unpack(a[1])
    return 'M',a[3],inv(a[2]),a[1]

def prefix(k,m,wide,events,digest):
    def P(l,j):
        return l<2 or (j<k and (j==0 or (l+j)%3!=0)) or (wide and l==j)
    def q(l,j):
        if l<2 and j>=m:
            return mul(G[(2*l+3)%6],G[(j+1)%6])
        return G[(l*j+2*l+5*j+1)%6]
    def a(t):return t+m
    def b(u,v):return (u+v)%2
    def project(t,u,v):
        return a(t),inv(q(b(u,v),a(t))),b(u,v)
    def multiply(A,B,flip=False):
        def project_if(Z):
            if Z[0]=='M': return Z[1:]
            t,u,v=Z[1:]
            if not flip:return project(t,u,v)
            p,r=unpack(t)
            i,x,l=project(pack(u,v),p,r)
            return l,inv(x),i
        if A[0]==B[0]=='T':return 'T',A[1],*B[2:]
        i,x,l=project_if(A)
        j,y,n=project_if(B)
        require(P(j,l) if flip else P(l,j))
        return 'M',i,triple(x,inv(q(j,l)) if flip else q(l,j),y),n
    left,right,out=set(),set(),set()
    guards={}
    bound=0
    def reservations(n,exclude=None):
        if n not in guards:
            slots=[j for j in range(k) if j!=exclude]
            guards[n]=tuple(slots[:m]) if not wide else ()
            require(wide or len(guards[n])==m)
        return guards[n]
    def put(L,R,kind):
        nonlocal bound
        Y=multiply(L,R)
        require(L not in left and R not in right and Y not in out)
        require(turn(turn(L))==L and turn(turn(R))==R)
        require(multiply(turn(R),turn(L),True)==turn(Y))
        left.add(L)
        right.add(R)
        out.add(Y)
        _,i,g,n=Y
        for t,j in enumerate(reservations(n)):
            for z in G:
                require(('M',j,z,n) not in right or ('M',t,z,n) in out)
        bound=max(bound,i,n,R[1],L[3] if L[0]=='M' else L[2])
        events[kind]+=1
        digest.update(repr((L,R,Y)).encode('ascii'))
    def forced(i,g,n,kind):
        j=reservations(n)[i]
        l=bound+1
        while not P(l,j):l+=1
        put(('M',i,inv(q(l,j)),l),('M',j,g,n),kind)
    for i,x,l in product(range(9),G,range(8)):
        z=('M',i,x,l)
        if z not in left:
            n=bound+1
            j=0
            reservations(n,j)
            put(z,('M',j,one,n),'request_left')
        if z not in right:
            u=reservations(l)
            if i in u and ('M',u.index(i),x,l) not in out:
                forced(u.index(i),x,l,'request_reserved_right')
            else:
                put(('M',bound+1,one,0),z,'request_free_right')
        if z not in out:
            if wide:
                j=bound+1
                put(('M',i,mul(x,inv(q(j,j))),j),('M',j,one,l),'request_wide_output')
            elif i<m:
                forced(i,x,l,'request_reserved_output')
            else:
                u=bound+1
                j=bound+k+1
                I,d,L=project(i-m,u,0)
                y=mul(inv(mul(d,q(L,j))),x)
                put(('T',i-m,u,0),('M',j,y,l),'request_top_left')
        require(z in out and z in left and z in right)
    # The reserved top-left entries have third coordinate 0. Test their shifts.
    for t,u,v in [x[1:] for x in left if x[0]=='T']:
        require(v==0)
        for w in (0,1,7):
            X=('T',t,u,w+1)
            Y=('T',t,u,w)
            require(X not in left and multiply(X,Y)==Y)
            require(multiply(turn(Y),turn(X),True)==turn(Y))
            events['top_shift']+=1

def capacities():
    def match(k,m,s,removed):
        slots=[x for x in product(range(k),range(s)) if x!=removed]
        used={}
        def grow(z,seen):
            for w in slots:
                if w in seen:continue
                seen.add(w)
                if w not in used or grow(used[w],seen):
                    used[w]=z
                    return True
            return False
        return all(grow(z,set()) for z in product(range(m),range(s)))
    count=Counter()
    for s,k,m in product((1,2,3,4,6),range(1,7),range(8)):
        for removed in [None,*product(range(k),range(s))]:
            good=match(k,m,s,removed)
            require(good==(m+int(removed is not None)<=k))
            count['checked']+=1
            count['feasible']+=good
            count['critical_removed']+=bool(removed is not None and k==m)
    return count

if __name__=='__main__':
    counts=Counter()
    digest=sha256()
    tests=[(k,m,False) for k in range(1,6) for m in range(k)]+[(1,8,True)]
    for a in tests:prefix(*a,counts,digest)
    require(len(counts)==7 and all(counts.values()))
    print(json.dumps(dict(status='PASS',group='S3',tables=len(tests),requests_per_role=9*6*8,
        events=counts,trace_sha256=digest.hexdigest(),tagged_slots=capacities()),indent=2,sort_keys=True))
