"""Verify the release as extracted, including the second logged run and finite check."""
from pathlib import Path
from hashlib import sha256
import subprocess, sys, json, runpy

base = Path(__file__).resolve().parents[1]
def check(ok, message):
    if not ok:
        raise ValueError(message)

names=set()
for line in (base / 'SHA256SUMS').read_text(encoding='utf8').splitlines():
    digest, name = line.split('  ',1)
    p = (base/name).resolve()
    check(p.is_relative_to(base) and name not in names, 'path '+name)
    check(sha256(p.read_bytes()).hexdigest()==digest, 'digest '+name)
    names.add(name)
print('PASS manifest files',len(names),flush=True)
def run(*args):
    return subprocess.run([sys.executable, '-B', '-X', 'utf8', *args],cwd=base,check=True,
        capture_output=True,encoding='utf8').stdout
receipt=json.loads(run('Lean/verify.py','--check-record'))
check(receipt['status']=='PASS','first audit')
audit=runpy.run_path(str(base/'Lean'/'verify.py'))
pins,mods,proofs=audit['inputs']()
log=(base/'验收'/'rebuild.txt').read_text(encoding='utf8')
summary,txt,proof_index,copies = audit['audit_text'](log,mods,proofs,pins)
check(log.endswith('PASS full project'+'\n'),'incomplete rerun')
check('BINARY PIN '+receipt['pinned_lean_files']+'\n' in log,'binary version')
check('INVENTORY '+receipt['inventory_sha256']+'\n' in log,'rerun inventory')
for k,v in summary.items():
    if not k.startswith('sampled_'):
        check(v==receipt[k],k)
for p,content in [('Lean/inventory.tsv',txt),('验收/具名定理索引.tsv',proof_index),('验收/同名副本.tsv',copies)]:
    check((base/p).read_text(encoding='utf8')==content, 'record '+p)
print('PASS both logs and full inventory',receipt['inventory_sha256'])
check(json.loads(run('验收/finite_check.py'))==json.loads((base/'验收'/'finite_check.json').read_text(encoding='utf8')),'grid')
print('PASS finite comparison')
check(json.loads(run('验收/check_labels.py'))==json.loads((base/'验收'/'check_labels.json').read_text(encoding='utf8')),'label comparison')
print('PASS C2, S3 and tagged capacity checks')
evidence = base/'验收'
first = (evidence/'clean.txt').read_text(encoding='utf8')
check((evidence/'prefreeze.sha256').read_bytes()==(base/'Lean'/'inputs.sha256').read_bytes(),'prefreeze')
prior = {n:h for h,n in (line.split('  ',1) for line in
         (evidence/'parent.sha256').read_text(encoding='utf8').splitlines())}
original = [n for n in names if n in prior and n.startswith('Lean/') and n!='Lean/Main.lean'
            and n not in ['Lean/inputs.sha256','Lean/inventory.tsv']]
for n in original:
    check(sha256((base/n).read_bytes()).hexdigest()==prior[n], 'parent source '+n)
check(len([n for n in original if n.endswith('.lean') and '/audit/' not in n])==28,'parent module count')
check('Lean/verify.py' in original and 'Lean/audit/Replay.lean' in original,'audit tools')
check('Lean/toolchain.sha256' in original, 'parent toolchain')
print('PASS parent modules, inherited tools, toolchain and prefreeze')
import re
def rows(t,kind):
    return sorted(s for s in t.splitlines() if s.startswith(kind+' '))
for key in ['AX','THM','RECHECK','REPLAY','PROBE','MODULE','>']:
    check(rows(first,key)==rows(log,key),'logs '+key)
check(len(rows(log,'UTC'))==2 and rows(first,'UTC')!=rows(log,'UTC'),'independent timestamps')
for n in ['clean','rebuild']:
    record=audit['receipt'](evidence/(n+'.txt'),pins,mods,proofs)
    rw=json.loads(record['receipt.json'])
    check(rw==json.loads((evidence/('receipt.json' if n=='clean' else 'receipt2.json')).read_text(encoding='utf8')),n+' receipt')
    check(record['同名副本.tsv']==copies and record['具名定理索引.tsv']==proof_index,n+' indexes')
report = (base/'声明对照.md').read_text('utf8')
for m,i,priv,t in proofs:
    if 'Lean/'+m+'.lean' in original:continue
    check(f'[{t}](Lean/{m}.lean#L{i})' in report,'theorem link '+t)
print('PASS both full inventories, probe hashes, theorem links and receipts')

# Recompute the exact probe inputs and independently locate each printed type.
def gen(ns):
    return ''.join('#check '+n+'\n#print axioms '+n+'\n' for n in ns)
def stamp(s,path):
    return 'PROBE '+sha256(s.encode('utf8')).hexdigest()+'  '+path
probe=[]
for m in mods:
    p=[n for k,i,v,n in proofs if k==m and v]
    if p:
        src=(base/'Lean'/(m+'.lean')).read_text(encoding='utf8')
        probe.append(stamp(src+'\n'+gen(p),'Private/'+m+'.lean'))
probe.append(stamp('import Main\n'+gen(n for _,_,v,n in proofs if not v),'Public.lean'))
for transcript in (first,log):
    check([s for s in transcript.splitlines() if s.startswith('PROBE ')]==probe,'probe generation')
    for m,i,priv,t in proofs:
        check(len(re.findall('^'+re.escape(t)+r'(?=\s|\.\{)',transcript,re.M))==1,'#check '+t)
    check('MODULE ORDER '+' '.join(mods)+'\n' in transcript,'order')
    check('NAMED '+str(len(proofs))+'\n' in transcript,'proof count')
    check('Isolated empty temporary build.' in transcript,'empty directory guard')
    check(all(0<=int(peak)<=8192 and int(free)>=6150 for free,peak in re.findall(
        r'^min free MiB=(\d+) peak sampled private MiB=(\d+)$',transcript,re.M)),'memory')
check(sha256((base/'Lean'/'inputs.sha256').read_bytes()).hexdigest()==
      '32598777f2b85a35b32699779800b30f529e84f3e21583b95ba3f61e3f1b4d69','release pin')
check(len(mods)==45 and len(proofs)==366,'coverage')
for m in mods:
    text=audit['comments_removed']((base/'Lean'/(m+'.lean')).read_text('utf8'))
    check(not re.search(r'\bby\s+decide\b(?!\s+\+kernel)',text),m+' finite proof')
print('PASS reconstructed probes, every printed type, locks and memory guards')
for key in ['check_cut','check_routes']:
    expected=json.loads((evidence/(key+'.json')).read_text(encoding='utf8'))
    check(expected['status']=='PASS' and json.loads(run('验收/'+key+'.py'))==expected,key)
    print('PASS',key)
