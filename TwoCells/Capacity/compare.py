"""Verify logs, parent-free project sources and equality of both isolated builds."""
from pathlib import Path
import sys, json, re, hashlib
from collections import Counter
root=Path(__file__).resolve().parent
def ok(x):
    if not x: raise RuntimeError('comparison failed')
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def inspect(d):
    a=json.loads((d/'receipt.json').read_text(encoding='utf8'))
    ok(a['passed'] and set(a['ax'])=={'Classical.choice','propext','Quot.sound'})
    ok(sha(root/'lean-lock.json')==a['distribution']['sha256'])
    ok(len(a['commands'])==len(a['counts'])+4)
    for cmd in a['commands']:
        ok(cmd['exit']==cmd['stderr_bytes']==0)
        for s in ('stdout','stderr'):
            ok(sha(d/(cmd['tag']+'.'+s))==cmd[s+'_sha256'])
    ok(sha(root/'parents.json')==a['parent_lock'] and sha(root/'verify.py')==a['verifier'])
    for f,h in a['source'].items():
        ok(sha(root/f if f in ('Replay.lean',) else root/'Lean'/f)==h)
    ok(set(a['counts'])=={f.stem for f in (root/'Lean').glob('*.lean')})
    replay=(d/'Replay.stdout').read_text(encoding='utf8')
    decls=re.findall(r'^AX (\S+) (.+?) #\[',replay,re.M)
    ok(Counter(m for m,n in decls)==a['counts'])
    main=re.findall(r'^REPLAY (.+)$',replay,re.M)
    extra=re.findall(r'^RECHECK (\S+) (.+)$',replay,re.M)
    ok(len(decls)==len(set(decls)))
    seen=set()
    repeats=[]
    for m,n in decls:
        if n in seen:repeats.append((m,n))
        seen.add(n)
    ok(repeats==extra)
    ok(len(re.findall(r'^MODULE ',replay,re.M))==a['modules'])
    ok(all(t in decls for t in extra))
    ok(len(main)==len(set(main))==int(re.search(r'^DELTA (\d+)$',replay,re.M)[1]))
    ok(Counter(n for m,n in decls)==Counter(main)+Counter(n for m,n in extra))
    ok(len(decls)==a['declarations'] and a['theorems']==len(re.findall(r'^THM ',replay,re.M)))
    ok(len(set(re.findall(r'^BASE (.+)$',replay,re.M)))==a['base_count'])
    ok(('replaying MixedFamily with --fresh' in (d/'leanchecker.stdout').read_text(encoding='utf8')))
    a['distinct']=len(main)
    a['duplicate_copies']=extra
    a['min_sampled_free_mib']=min(c['sampled_free_min_mib'] for c in a['commands'])
    return a
paths=[Path(p) for p in sys.argv[1:]] or [root/'evidence'/d for d in ('cleanA','cleanB')]
u,v=map(inspect,paths)
for k in ('source','objects','tool','distribution','counts','declarations','distinct','duplicate_copies','lean'):
    ok(u[k]==v[k])
for i,j in zip(u['commands'],v['commands']):
    for k in ('tag','cmd','exit','stdout_sha256','stderr_sha256'):ok(i[k]==j[k])
data={k:u[k] for k in ('lean','modules','declarations','theorems','distinct','duplicate_copies',
          'base_count','probes','definitions','ax','distribution')}
data['min_sampled_free_mib']=[u['min_sampled_free_mib'],v['min_sampled_free_mib']]
data['calls_per_round']=len(u['commands'])
data['handwritten']={f.stem:len(re.findall(r'^(?:@\[simp\] )?(?:private )?(?:theorem|lemma) ',f.read_text(encoding='utf8'),re.M))
                     for f in sorted((root/'Lean').glob('*.lean'))}
data['handwritten_total']=sum(data['handwritten'].values())
for name in ['Audit.lean','named.tsv']:ok(sha(paths[0]/name)==sha(paths[1]/name))
data['new_handwritten']=sum(data['handwritten'][m] for m in u['new'])
data['new_entries']=sum(u['counts'][m] for m in u['new'])
data['new_modules']=len(u['new'])
data['passed']=True
print(json.dumps(data,indent=2))
