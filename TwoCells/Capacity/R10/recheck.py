from pathlib import Path
import itertools,json,re,hashlib
from collections import Counter
Q=range(625);V=list(itertools.product(range(5),repeat=4))
def enc(a,b,c,d):return (a%5)*125+(b%5)*25+(c%5)*5+d%5
def add(x,y):return enc(*(i+j for i,j in zip(V[x],V[y])))
def mul(x,y):
 a,b,c,d=V[x];p,q,r,s=V[y];return enc(a*p+b*r,a*q+b*s,c*p+d*r,c*q+d*s)
def adj(x):
 a,b,c,d=V[x];return enc(d,-b,-c,a)
def cert(s):
 f=[adj(i) for i in s];p=[mul(i,y) for i,y in enumerate(f)];a=[add(i,y) for i,y in enumerate(f)]
 assert sorted(f)==sorted(p)==list(Q) and all(s[s[i]]==i for i in Q)

 return dict(q=5,s=s,F=f,P=p,S=a,missing=sorted(set(Q)-set(a)))
def pack(x):return hex(sum(t<<(10*i) for i,t in enumerate(x)))
def mark(y):return hex(sum(1<<i for i in sorted(set(y))))
def olddata(d):
 old=json.loads((d/'witness.json').read_bytes())
 assert all(old[k]==v for k,v in cert(old['s']).items())
 S=old['S'];F=old['F'];P=old['P']
 A=sorted(i for i in Q if S.count(S[i])>1)
 f={F[i] for i in A};p={P[i] for i in A};a=set(Q)-{S[i] for i in set(Q)-set(A)}
 E=[(x,y,mul(x,y),add(x,y)) for x,y in itertools.product(A,sorted(f)) if mul(x,y) in p and add(x,y) in a]
 H=sorted(a-{s for x,y,u,s in E})
 assert len(H)==16 and set(H)<=set(old['missing']) and len(A)==56
 return dict(rows=A,holes=H,candidates=E),dict(rowList=pack(A),holeList=pack(H),prodMask=mark(p),holeMask=mark(H),
  nameH=pack([H.index(i) if i in H else 0 for i in Q]),nameA=pack([A.index(i) if i in A else 0 for i in Q]))

if not __debug__:raise RuntimeError('Run without -O.')
d=Path(__file__).resolve().parent
c=json.loads((d/'witness.json').read_bytes());data,z=olddata(d)
A=data['rows'];F=c['F'];P=c['P'];S=c['S']
sets=[A,[F[t] for t in A],[P[t] for t in A]]
E=[(x,y,mul(x,y)) for x,y in itertools.product(*sets[:2]) if mul(x,y) in sets[2]]
cols={56*j+i:[] for j,L in enumerate(sets) for i in range(56)}
keys=[tuple(56*j+L.index(t[j]) for j,L in enumerate(sets)) for t in E]
for i,t in enumerate(keys):
 for a in t:cols[a].append(i)
defs=[];sol=[];sizes=Counter()
def dfs(C,L):
 if not C:
  T=F.copy()
  for i in L:T[E[i][0]]=E[i][1]
  assert sorted(T)==sorted(mul(x,y) for x,y in enumerate(T))==list(Q)
  sol.append(T);return '.done'
 j=min(C,key=lambda j:len(C[j]))
 R=C[j];nodes=[]
 for i in R:
  K=dict(C);D=set()
  for r in keys[i]:D.update(K.pop(r))
  for l in D:
   for a in keys[l]:
    if a in K:K[a]=[m for m in K[a] if m!=l]
  nodes.append(dfs(K,L+[i]))
 name=f'node{len(defs)}'
 sizes[len(R)]+=1
 expr=nodes[-1] if nodes else '.done'
 for i,N in reversed(list(zip(R,nodes))[:-1]):
  expr=f'if t == {E[i]} then {N} else {expr}'
 defs.append(f'def {name} : Fork := .ask {j} (fun {"t" if len(R)>1 else "_"} => {expr})')
 return name
root=dfs(cols,[])

assert F in sol and len(sol)==2
alt=next(x for x in sol if x!=F)
sa=[add(i,y) for i,y in enumerate(alt)]

def choice(i,j):
 if j==i+1:return f'm{i}'
 k=(i+j)//2
 return '(if i<'+str(k)+' then '+choice(i,k)+' else '+choice(k,j)+')'
m='\n'.join(f'def m{j} : List Triple := {[E[i] for i in l]}' for j,l in cols.items())
inv=lambda l:pack([l.index(t) for t in Q])
code='''import Fork
namespace Repair
open Function Finset SumFive
set_option maxHeartbeats 30000000
set_option maxRecDepth 35000
noncomputable section
'''+m+'\n\ndef menu (i : ℕ) := if i<168 then '+choice(0,168)+' else m0\n\n'+'\n'.join(defs)+f'''
def tree := {root}
def pos : ℕ := {pack([sets[2].index(i) if i in sets[2] else 0 for i in Q])}
def altVal : ℕ := {pack(alt)}
def altInv : ℕ := {inv(alt)}
def altP : ℕ := {inv([mul(x,y) for x,y in enumerate(alt)])}
def oldMatch : ℕ := {pack([S.index(t) if t in S else 0 for t in Q])}
def altT (x : T) := vec (rd altVal (num x))
def alt (X : M) := mat (altT (en X))
def copy (F : M → M) (i : ℕ) := triple F (mat (row i))
def seenTest (i j : ℕ) :=
  let x := row i
  let y := ft (row j)
  let p := num (mulT x y)
  let r : Triple := (num x,num y,p)
  !(bit prodMask p) ||
    ((menu i).contains r && (menu (56+j)).contains r && (menu (112+rd pos p)).contains r)

theorem incidences (i j : Fin 56) : seenTest i j=true := by
  have h : (List.range 56).all (fun i => (List.range 56).all (seenTest i)) = true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
    j.val (List.mem_range.mpr j.isLt)

theorem accepted : check menu (copy f) (copy alt) tree [] = true := by decide +kernel
end
end Repair
'''

code=re.sub('^def ','noncomputable def ',code,flags=re.M)
assert (d/'Lean/Certificate.lean').read_text('utf8').strip()==code.strip()
assert json.loads((d/'alternative.json').read_bytes())==dict(F=alt,P=[mul(x,y) for x,y in enumerate(alt)],S=sa)
assert json.loads((d/'obstacle.json').read_bytes())==json.loads(json.dumps(data))
assert len(set(sa))==597 and set(sa)==set(S)
assert [i for i in Q if alt[i]!=F[i]]==[73,82,352,578]
def verifytable(y,stem):
 assert all(y[k]==v for k,v in cert(y['s']).items())
 r=(d/('Lean/'+stem+'.lean')).read_text('utf8')
 s=y['S'];w=sorted(set(s))
 for key,v in dict(vals=pack(y['F']),invF=inv(y['F']),invP=inv(y['P']),reps=pack([s.index(i) for i in w]),names=pack([w.index(i) if i in w else 0 for i in Q])).items():
  assert any(s.endswith('def '+key+' : ℕ := '+v) for s in r.splitlines()),key
 return dict(values=len(w),fibers=dict(Counter(Counter(s).values())),absent=y['missing'])
new=json.loads((d/'best.json').read_bytes())
r=verifytable(new,'Improved')
assert r['values']==617
hunt=(d.parent/'evidence/hunt.log')
if hunt.exists():assert list(map(int,[x for x in hunt.read_text().splitlines() if len(x)>1200][-1].split()))==new['s']
for name,value in z.items():
 assert any(s.endswith('def '+name+' : ℕ := '+value) for s in (d/'Lean/Obstacle.lean').read_text('utf8').splitlines()),name
print(json.dumps(dict(old=verifytable(c,'SumFive'),new=r,unlocked=len(A),fixed=625-len(A),
 changedOutside=sum(new['F'][x]!=F[x] for x in Q if x not in A),exactRows=len(E),
 edgesWithUnoccupiedSum=len(data['candidates']),forcedHoles=data['holes'],pivots=len(defs),branches=dict(sizes),
 leaves=len(sol),secondChanged=[i for i in Q if alt[i]!=F[i]],secondSameSumSet=True),indent=1))

