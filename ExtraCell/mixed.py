"""Finite audits for the asymmetric paper extension. No theorem uses these outputs."""
from collections import Counter
from itertools import product
from math import inf
import json
from cell import require, centers, diagonal, mid, asymmetric, cyclic
from crosscheck import groupS3

# a=2,b=5,r=2,s=15. Extra support at (5,2). T=i,u,v.
def left(t,j,k):
    i,u,v=t
    if j<2 or (j==2 and u==v==0):return int(i<k)
    return max(4,j)
def right(t,l):
    i,u,v=t
    if l<5:return l
    return 5 if u==v==0 else (21 if not v else 21+u)
def support(l,j):return l<5 or j<2 or (l==5 and j==2)
def mul(M,k,x,y):
    if x[0]=='M' and y[0]=='M' and support(x[3],y[1]):
        return x[1],y[3],M[x[2]][y[2]]
    if x[0]=='M' and y[0]=='T':return x[1],right(y[1:],x[3]),x[2]
    if x[0]=='T' and y[0]=='M':return left(x[1:],y[1],k),y[3],y[2]

def build(M,k):
    n=len(M)
    G=range(n)
    require(k==2*n,"threshold")
    w={}
    Y=[*range(5),*range(6,21)]
    for i in range(4):
        for x,y,g,c in diagonal(M):
            m=(i+c)%4
            w[i,m,g]=mid(i,x,5),mid(2,y,m)
    for pos,m in enumerate(Y[4:]):
        i=int(pos<2)
        for y in G:
            w[i,m,y]=('T',pos*n+y,0,0),mid(2,y,m)
    core=set(product(range(4),Y,G))
    slots,_=centers(core-set(w),range(5),range(2),G)
    require(slots is not None,"remaining Hall matching")
    for h,(t,(s,i,z,x)) in enumerate(slots.items(),101):
        a,m,g=t
        if s:
            y=next(v for v in G if M[v][x]==g)
            w[t]=mid(a,y,h),mid(z,x,m)
        else:
            y=next(v for v in G if M[x][v]==g)
            w[t]=mid(a,x,z),mid(h,y,m)
    frame=set(product(range(5),range(22),G))
    for pos,t in enumerate(sorted(frame-set(w)),10000):
        i,m,g=t
        if i==4:w[t]=('T',pos,1,1),mid(4,g,m)
        elif m==5:w[t]=mid(i,g,pos),('T',pos,0,0)
        else:w[t]=mid(i,g,21),('T',pos,0,1)
    require(set(w)==frame and all(mul(M,k,x,y)==t for t,(x,y) in w.items()),"bad product")
    for side in range(2):
        require(len(set(v[side] for v in w.values()))==len(w),"collision")
    return w

def finite_check():
    results=[]
    for M in [cyclic(1),cyclic(2),groupS3()]:
        n=len(M)
        for k in (2*n-1,2*n):
            T=list(product((0,k-1,k,k+1),(0,1,10**20),(0,1)))
            for t,v in product(T,repeat=2):
                z=(t[0],*v[1:])
                for j in [0,1,2,3,4,30]:
                    require(left(z,j,k)==left(t,left(v,j,k),k),"left composition")
                for l in [0,4,5,6,20,21,10**22]:
                    require(right(z,l)==right(v,right(t,l)),"right composition")
            for t,l,j in product(T,range(24),range(7)):
                require(support(l,left(t,j,k))==support(right(t,l),j),"link")
            ans=asymmetric(2,5,2,15,n,[inf,k])
            # Omit the unrestricted d=0 row, count H,D,exceptional left inputs and rare tops.
            demand=3*20*n
            available=(3*5+2*20+3)*n+k
            require(ans==(demand<=available),"asymmetric cut")
            w=build(M,k) if ans else None
            results.append(dict(n=n,k=k,verdict=ans,demand=demand,capacity=available,
                targets=len(w) if w else None,witness=[[t,*w[t]] for t in sorted(w)] if w and n<=2 else None))
    return results

def independent_bounds():
    # For the finite asymmetric board test all subsets of removed deep columns.
    stats=Counter()
    for a,b,r,s,n in product(range(1,5),range(1,4),range(1,6),range(1,9),[1,2,3,6]):
        for tail in product((0,1,n,2*n+1,inf),repeat=a-1):
            tc=(inf,*tail)
            p=a+r
            q=b+s
            ans=asymmetric(a,b,r,s,n,tc)
            bound=(p*q*n<=(p*b+q*(a+1))*n)
            for bits in range(1<<a):
                rows=r+bits.bit_count()
                top=sum(tc[i] for i in range(a) if bits>>i&1)
                bound=bound and rows*q*n<=(rows*(b+1)+q*a)*n+top
            require(ans==bound,"cut family")
            stats['positive' if ans else 'negative']+=1
    return dict(stats)
if __name__=='__main__':
    print(json.dumps(dict(rare=finite_check(),finite_bounds=independent_bounds()),indent=2))
