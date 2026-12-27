"""Finite independent checks. Neither imports Lean nor decides an infinite CM by truncation."""
from itertools import product, permutations
import json

def require(v):
    if not v: raise ValueError('invariant failed')

I=range(2)
T=list(product(I,repeat=2))
B=[(0,), (1,)]
M=list(product(I,repeat=3))
S=T+M+B
pos={x:i for i,x in enumerate(S)}
def table(q,a,b,d):
    z={p:(a[p[0]],d[2*p[0]+p[1]],b[p[1]]) for p in T}
    def mul(X,Y):
        if Y in B:return Y
        if X in B:return B[0]
        if X in z and Y in z:return (X[0],Y[1])
        i,x,l=z.get(X,X)
        j,y,m=z.get(Y,Y)
        t=q[2*l+j]
        return (i,x^t^y,m) if t>=0 else B[0]
    return [[pos[mul(x,y)] for y in S] for x in S]

def bits():
    tests=ok=linked=grids=admissible=0
    for q in product((-1,0,1),repeat=4):
        if any(all(q[2*i+j]<0 for i in I) or all(q[2*j+i]<0 for i in I) for j in I):continue
        grids+=1
        for a,b in product(T,repeat=2):
            p=all(q[2*u+j]>=0 for u in b for j in a)
            linked+=p
            separable = p and any(all(q[2*u+j]==(r[u]^s[j]) for u in b for j in a)
                                  for r,s in product(T,repeat=2))
            acc=[]
            for d in product(I,repeat=4):
                tests+=1
                m=table(q,a,b,d)
                A=range(len(S))
                assoc=all(m[xy][k]==m[i][m[j][k]] for i in A for j,xy in enumerate(m[i]) for k in A)
                if assoc:
                    acc.append(d)
                    ok+=1
                    require(all(any(m[m[x][y]][x]==x for y in A) for x in A))
                    ideals=[{m[m[x][t]][y] for x in A for y in A} for t in A]
                    require(all(ideals[pos[t]]=={pos[u] for u in S if
                        {1:0,3:1,2:2}[len(u)]<={1:0,3:1,2:2}[len(t)]} for t in S))
            expected=[tuple(q[2*b[u]+a[i]] for i,u in T)] if separable else []
            require(acc==expected)
            admissible+=separable
    require(ok==admissible and ok<linked)
    return dict(elements=len(S),labelled_supports=grids,tables=tests,
                supported_projection_pairs=linked,associative_tables=ok,
                supported_but_not_separable=linked-admissible)

def group_check():
    # S3 as six explicit permutations, multiplication by composition.
    G=list(permutations(range(3)))
    def mul(x,y): return tuple(x[y[i]] for i in range(3))
    e=G[0]
    iv={x:next(y for y in G if mul(x,y)==e) for x in G}
    sep={tuple(mul(f[i],f[2+j]) for i,j in T) for f in product(G,repeat=4)}
    tests=ok=transport=solves=0
    for q in product(G,repeat=4):
        tests+=1
        d=lambda i,u:iv[q[2*u+i]]
        valid=all(mul(mul(d(i,u),q[2*u+j]),d(j,v))==d(i,v)
                  for i,u,j,v in product(I,repeat=4))
        require(valid==(q in sep))
        if not valid:continue
        ok+=1
        for i,u,j,g in product(I,I,I,G):
            z=mul(iv[d(i,0)],g)
            y=mul(d(j,0),z)
            require(mul(mul(d(i,u),q[2*u+j]),y)==g)
            transport+=1
    for g,p,y in product(G,repeat=3):
        x=mul(g,iv[mul(p,y)])
        require(mul(mul(x,p),y)==g)
        require(mul(mul(g,p),iv[p])==g)
        solves+=1
    # The local transversal search includes C2 only. The global proof is in Lean.
    return dict(full_rectangles=tests,separable=ok,normalized_products=transport,
                noncommuting_equations=solves)

def injection_check():
    # Match every labelled target to a slot. In the vertical test, reserve
    # exactly one tagged cell beforehand, not an entire unlabelled row.
    def match(targets,slots):
        used={}
        def step(t,seen):
            for s in slots:
                if s in seen:continue
                seen.add(s)
                if s not in used or step(used[s],seen):
                    used[s]=t
                    return True
            return False
        return all(step(t,set()) for t in targets)
    tests=yes=0
    for size,k,r,side in product((1,2,3,4,6),range(1,7),range(8),range(2)):
        targets=list(product(range(r),range(size)))
        slots=list(product(range(k),range(size)))[side:]
        ans=match(targets,slots)
        require(ans==(r+side<=k))
        tests+=1
        yes+=ans
    return dict(tests=tests,matched=yes,scope='finite slice bounds only')

def damage():
    def P(l,j):return (l==0 or j==0)
    def Q(l,j):return (l==0 and (j==0 or j>2)) or (j==0 and l>2) or (l==j and 0<l<=2)
    return [[l,j] for l,j in product(range(10),repeat=2) if P(l,j)!=Q(l,j)]

if __name__=='__main__':
    print(json.dumps(dict(C2=bits(),S3=group_check(),capacities=injection_check(),
          changes_10x10=damage(),C2_local_CM=sum(len({i^v[i] for i in I})==2
          for v in permutations(I))),indent=2))
