"""Offline, one worker, pinned Lean 4.19 distribution and imported external objects."""
import argparse, os,sys, json, re, tempfile, shutil, time, ctypes, subprocess, hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--config',type=Path,default=Path('lean-config.json'))
parser.add_argument('--out',type=Path,required=True)
a=parser.parse_args()
cfg=json.loads(a.config.read_text('utf-8-sig'))
exe=Path(cfg['lean'])
lock=json.loads((root/'lock.json').read_bytes())
mods=lock['modules']
def ensure(p,msg):
 if not p:raise RuntimeError(msg)
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for chunk in iter(lambda:f.read(1<<20),b''):h.update(chunk)
 return h.hexdigest()
def put(p,u):p.write_text(json.dumps(u,ensure_ascii=False,indent=1),encoding='utf8')
def free():
 if os.name!='nt':return 1000000
 q=(ctypes.c_ulonglong*8)();q[0]=64
 ensure(ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(q)),'memory')
 return q[2]//1048576
def src(n):return (root if n=='Replay' else root/'Lean')/(n+'.lean')
def source():return {n:sha(src(n)) for n in [*mods,'Replay']}
out=a.out.resolve()
out.mkdir(exist_ok=False,parents=True)
env=dict(os.environ,LEAN_NUM_THREADS='1',PATH=str(exe.parent)+os.pathsep+os.environ['PATH'])
for k in ['LEAN_OPTIONS','LEAN_OPTS','LEAN_ABORT_ON_PANIC','LEAN_SRC_PATH','LEAN_SYSROOT']:env.pop(k,None)
ensure(sha(exe)==lock['tool'],'wrong lean')
ensure({f.stem for f in (root/'Lean').glob('*.lean')}==set(mods),'module list')
data=dict(tool=sha(exe),lock=sha(root/'lock.json'),sources=source(),verifier=sha(root/'verify.py'),objects={},calls=[])
ensure(all(data['sources'][k]==v for k,v in lock['parents'].items()),'parent')
opts=['-j1','-s131072','-DwarningAsError=true','-DElab.async=false']
def run(tag,cmd):
 print(tag,flush=True)
 t=time.monotonic()
 while free()<4900:
  if time.monotonic()-t>1200:raise MemoryError('waiting for headroom')
  time.sleep(4)
 s=out/(tag+'.stdout');e=out/(tag+'.stderr')
 with s.open('wb') as f,e.open('wb') as g:
  p=subprocess.Popen([str(exe),*cmd],cwd=w,env=env,stdin=subprocess.DEVNULL,stdout=f,stderr=g)
  avail=free()
  while p.poll() is None:
   avail=min(avail,free())
   if avail<2000 or time.monotonic()-t>1800:
    p.terminate();p.wait();raise RuntimeError('memory or timeout')
   time.sleep(.3)
 data['calls'].append(dict(tag=tag,cmd=cmd,exit=p.returncode,stdout=sha(s),stderr=sha(e),seconds=round(time.monotonic()-t,2),minFreeMiB=avail))
 put(out/'receipt.json',data)
 text=s.read_text(encoding='utf8')
 diagnostics='\n'.join(l for l in text.splitlines() if not l.startswith(('IMPORT\t','AX ','DECL ','THEOREM ')))
 ensure(not e.stat().st_size and p.returncode==0 and not re.search(r'error:|warning:|panic|uncaught|exception|sorry|failed|mismatch',diagnostics,re.I),tag+' '+diagnostics[-800:]+' '+e.read_text(encoding="utf8")[-300:])
 return text
with tempfile.TemporaryDirectory(prefix='fresh_',dir=out) as v:
 w=Path(v)
 ensure(not list(w.iterdir()),'not empty')
 env.update(LEAN_PATH=os.pathsep.join(map(str,[w,*cfg['packages']])),TEMP=v,TMP=v,TMPDIR=v)
 data['version']=run('version',['--version']).strip()
 ensure(data['version']==lock['version'],'version')
 for m in mods:
  p=src(m)
  t=p.read_text('utf8')
  ensure(not re.search(r'\b(unsafe|partial|axiom|admit|sorry|sorryAx|native_decide|ofReduce\w*|implemented_by|skipKernelTC|run_tac|run_cmd|extern|trustCompiler|initialize|opaque)\b|#(?:eval|run)',t),m)
  for b in re.findall(r'^import +([\w.]+)',t,re.M):
   ensure(b in data['objects'] or b.startswith('Mathlib.'),m+' import '+b)
  f=w/p.name;shutil.copyfile(p,f)
  ensure(sha(f)==data['sources'][m],m+' copy')
  z=run(m,opts+['-o',m+'.olean',f.name])
  for l in z.splitlines():ensure('depends on axioms:' in l or 'does not depend on any axioms' in l,m+l)
  data['objects'][m]=sha(w/(m+'.olean'))
 probes='Joint.shortest Joint.transfer Joint.join Joint.charge Joint.three Repair.checkSound Repair.accepted Repair.incidences Repair.local_iff Repair.altNe Repair.sharp Repair.duplicates Repair.distance Repair.localAnswer Repair.lower Repair.fixed Repair.six Improved.achieved SumFive.achieved'.split()
 audit='import AllResults\n'+''.join('#check '+n+'\n#print axioms '+n+'\n' for n in probes)
 audit+=''.join('#print '+n+'\n' for n in 'Repair.inside Repair.oldRow Repair.wanted Repair.outside Repair.lock Repair.changed Repair.ok Repair.check Joint.minima Joint.Represents Improved.f'.split())
 (out/'Audit.lean').write_text(audit,encoding='utf8')
 shutil.copyfile(out/'Audit.lean',w/'Audit.lean')
 z=run('Audit',opts+['Audit.lean'])
 for n in probes:ensure("'"+n+"' depends on axioms:" in z or "'"+n+"' does not depend on any axioms" in z,n)
 shutil.copyfile(src('Replay'),w/'Replay.lean')
 r=run('Replay',opts+['--run','Replay.lean'])
 deps={m:sha(Path(p)) for m,p in re.findall(r'^IMPORT\t([^\t]+)\t(.+)$',r,re.M)}
 ensure(len(deps)>2500 and all(lock['external'].get(m)==h for m,h in deps.items()),'external objects')
 put(out/'external.json',deps)
 data['external']=sha(out/'external.json')
 data['nBase']=len(deps)
 counts={m:int(n) for m,n in re.findall(r'^BATCH (\w+) (\d+)$',r,re.M)}
 ensure(list(counts)==mods and all(counts.values()),'batch')
 ax=re.findall(r'^AX (\w+) (.+?) #\[([^\]]*)\]$',r,re.M)
 union=sorted({v.strip() for _,_,s in ax for v in s.split(',') if v.strip()})
 ensure(union==['Classical.choice','Quot.sound','propext'],'axioms')
 ensure(all(counts[m]==sum(k==m for k,_,_ in ax) for m in mods),'entries')
 ensure(len(ax)==len({n for _,n,_ in ax})==sum(counts.values()),'unique declarations')
 ensure(set(probes)<={n for _,n,_ in ax},'theorem names')
 nt=len(re.findall(r'^THEOREM ',r,re.M))
 ensure(r.rstrip().endswith(f'PASS kernel replay: {len(mods)} modules, {len(ax)} declarations, {nt} theorems'),'replay')
 ensure(source()==data['sources'] and sha(exe)==data['tool'],'changed files')
 data.update(passed=True,modules=counts,declarations=len(ax),theorems=nt,axioms=union,probes=probes)
 put(out/'receipt.json',data)
 print('PASS',len(mods),len(ax),nt,len(deps),union)

