"""Independent finite traces on three explicitly infinite tables. No Lean files are read."""
from collections import Counter
from itertools import permutations,product
from hashlib import sha256
import json

def ensure(ok,msg):
    if not ok: raise ValueError(msg)
G=tuple(permutations(range(3)))
e=G[0]
def mul(*xs):
    v=e
    for x in xs: v=tuple(v[i] for i in x)
    return v
def inv(x):return tuple(x.index(i) for i in e)
def row(l):return G[(5*l+1)%6]
def col(j):return G[(j+2)%6]
def q(l,j):return mul(row(l),col(j))
def pair(j,s):return 0 if not j else 2*((j-1)//2)+1+s%2

def run(mode,n):
    # Middle triples; top elements start with the string T.
    box=mode=='two_sided'
    proj=mode=='strict'
    I=range(3 if box else 2 if proj else 1)
    J=range(3 if box else 0)
    def support(l,j):return l==0 or j<(2 if proj else 1)
    def alpha(t,j):
        r=t[1]
        return (0 if not r else r+1) if proj else pair(j,r) if box else j
    def beta(t,l):
        if proj:return 0 if support(l,alpha(t,0)) else None
        if box:return pair(l,t[2])
        return l if l%2==0 else 2
    def mult(a,b):
        if a[0]=='T':
            if b[0]=='T':return ('T',a[1],b[2],b[3])
            j,y,m=b
            i=alpha(a,j)
            return i,mul(inv(col(i)),col(j),y),m
        i,x,l=a
        if b[0]=='T':
            m=beta(b,l)
            if m is None:return None
            return i,mul(x,row(l),inv(row(m))),m
        j,y,m=b
        if not support(l,j):return None
        return i,mul(x,q(l,j),y),m
    seq=0
    def tm(i,j,y,m):
        nonlocal seq
        seq+=1
        r=(0 if i==0 else i-1) if proj else ((i-1)%2 if i else 0)
        return ('T',r,seq,0),(j,y,m)
    def mt(i,g,m):
        nonlocal seq
        seq+=1
        return (i,g,m),('T',2*seq,(m-1)%2 if m else 0,0)
    # Witnesses on the left use third coordinate zero, those on the right use even first.
    LL,RR,OO=set(),set(),set()
    mm=0
    alt={}
    events=Counter()
    transcript=sha256()
    def add(a,b,z,ev):
        nonlocal mm
        ensure(a not in LL and b not in RR and z not in OO,('conflict',ev,a,b,z))
        ensure(mult(a,b)==z,('bad product',a,b,z))
        LL.add(a);RR.add(b);OO.add(z)
        transcript.update(repr((a,b,z)).encode())
        mm=max(mm,z[0],z[2])
        for t in (a,b):
            if t[0]!='T':mm=max(mm,t[0],t[2])
        events[ev]+=1
    def need(i):return i in I and (not proj or i==1)
    def chart(i,g,m):
        # None means a protected middle left operand.
        if box or (not proj and m in alt):
            return (0,e,m) if alt.get(m)==(i,g) else None
        return (alt.get(m,0),g,m)
    for i,g,m in product(I,G,J):
        z=i,g,m
        if z==(0,e,1):
            x=inv(q(5,0))
            add((0,x,5),z,z,'box outside row')
            alt[5]=(0,x)
        elif z==(1,e,0):
            add(z,(5,inv(q(0,5)),0),z,'box outside column')
        else:add(*tm(i,i,g,m),z,'box top')
    def output(z):
        i,g,m=z
        if z in OO:return
        if i not in I:
            if z not in RR:add(*tm(i,i,g,m),z,'own right')
            else:
                j=mm+1
                add((i,e,0),(j,mul(inv(q(0,j)),g),m),z,'shift from high column')
        elif not need(i):
            j=mm+1
            add(*tm(i,j,mul(inv(col(j)),col(i),g),m),z,'unbounded sources')
        else:
            t=chart(i,g,m)
            if t is None:add(*mt(i,g,m),z,'own left')
            else:
                j,y,_=t
                l=mm+1
                x=mul(g,inv(mul(q(l,j),y)))
                add((i,x,l),t,z,'deep reserve')
                if box:alt[l]=(i,x)
    def left(t):
        i,x,l=t
        if t in LL:return
        if need(i) and t not in OO and chart(*t) is None:
            output(t);return
        if i not in I and x==e and l==0:
            for z in RR-OO:
                if z[0]==i:output(z);return
        j=1 if proj and l%3==0 else 0
        m=mm+1 if proj or box else 2*(mm+1)
        if proj:alt[m]=1-j
        else:alt[m]=None
        add(t,(j,e,m),(i,mul(x,q(l,j)),m),'new slice')
    def right(t):
        j,y,m=t
        if t in RR:return
        if j not in I and t not in OO:
            output(t);return
        for i,g in product(I,G):
            if need(i) and (i,g,m) not in OO and chart(i,g,m)==t:
                output((i,g,m));return
        i=mm+1
        add((i,e,0),t,(i,mul(q(0,j),y),m),'free right')
    requests=list(product(range(n),G,range(n)))
    for t in requests:
        left(t);right(t);output(t)
        ensure(t in LL and t in RR and t in OO,('request',t))
        injuries=[z for z in RR-OO if z[0]!='T' and z[0] not in I]
        ensure(len(set(z[0] for z in injuries))==len(injuries),'two injuries')
        ensure(all((i,e,0) not in LL for i,_,_ in injuries),'spent reserve')
    ensure(set(requests)<=LL&RR&OO,'coverage')
    ensure(all(z[3]==0 for z in LL if z[0]=='T'),'left top fibre')
    ensure(all(z[1]%2==0 for z in RR if z[0]=='T'),'right top fibre')
    # Direct test on the low sets at every touched slice.
    for m in {z[2] for z in OO} | set(alt):
        taken=set()
        for i,g in product(I,G):
            z=i,g,m
            if not need(i) or z in OO:continue
            b=chart(*z)
            if b is None:
                ensure(z not in LL and mult(*mt(*z))==z,('MT',z))
            else:
                ensure(b not in RR|taken and support(1000,b[0]),('MM',z,b))
                taken.add(b)
    return dict(requests_per_role=len(requests),triples=len(OO),events=events,
                pending_high=len(injuries),trace_sha256=transcript.hexdigest())


def graphs():
    # All 3-by-4 incidence matrices with column 0 universal.
    # Then all 3-by-4 matrices without any such restriction.
    c=Counter()
    def matching(R,forbidden):
        avail={0}
        for r in R:
            avail={t|(1<<j) for t in avail for j in range(4)
                   if j!=forbidden and r>>j&1 and not (t>>j&1)}
        return bool(avail)
    for rows in product(range(16),repeat=3):
        c['tables']+=1
        margin=min(sum(any(r>>j&1 for i,r in enumerate(rows) if mask>>i&1)
                       for j in range(4))-mask.bit_count() for mask in range(1,8))
        ok=matching(rows,-1)
        safe=all(matching(rows,j) for j in range(4))
        ensure(ok==(margin>=0) and safe==(margin>=1),'finite Hall')
        c['ordinary']+=ok;c['strict']+=safe
        if all(r&1 for r in rows):
            c['universal_zero']+=1
            ensure(matching(rows,0)==safe,'common deletion')
    return c

def check_cross():
    # Check both maps and both domain equations, including the flips of the group order.
    cases=0; failures=0
    for b in (lambda l: int(l!=0),lambda l:l if l%2==0 else 2):
        for l,j in product(range(18),repeat=2):
            tag=mul(q(l,0),inv(q(b(l),0)))
            ensure(b(b(l))==b(l) and (b(l)==0)==(l==0),'cross')
            if l and j:continue
            ensure(q(l,j)==mul(tag,q(b(l),j)),'link')
            for x,y in product(G,repeat=2):
                cases+=1
                ensure(inv(mul(x,q(l,j),y))==mul(inv(y),inv(q(l,j)),inv(x)),'opposite')
                failures+=inv(mul(x,q(l,j),y))!=mul(inv(x),inv(q(l,j)),inv(y))
    ensure(failures>0,'order not tested')
    return dict(anti=cases,incorrect_order_detected=failures)
res={mode:run(mode,10) for mode in ('strict','infinite_image','two_sided')}
res.update(status='PASS',finite_hall=graphs(),cross=check_cross(),group='S3')
print(json.dumps(res,indent=2,sort_keys=True))
