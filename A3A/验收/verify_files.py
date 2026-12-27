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
check(len([n for n in original if n.endswith('.lean') and '/audit/' not in n])==18,'parent module count')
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

for name in ['crosscheck','window_test']:
    check(json.loads(run('验收/'+name+'.py'))==json.loads((evidence/(name+'.json')).read_text(encoding='utf8')),name+' comparison')
    print('PASS',name)
for name in ['验收/finite_check.py','验收/finite_check.json','验收/check_labels.py','验收/check_labels.json','验收/旧材料核对.tsv']:
    check(sha256((base/name).read_bytes()).hexdigest()==prior[name],'parent '+name)
check(all(f'Lean/{m}.lean' in names for m in mods),'all source modules hashed')
check(all(str(path.relative_to(base).as_posix()) in names for tree in [base/'Lean',evidence] for path in tree.rglob('*') if path.is_file()),'incomplete manifest')
print('PASS finite checks, source coverage, evidence and inherited computations')

def probes():
    def body(items):
        return ''.join('#check '+t+'\n#print axioms '+t+'\n' for t in items)
    for m in mods:
        selected=[t for k,i,priv,t in proofs if k==m and priv]
        if selected:
            yield 'Private/'+m+'.lean',(base/'Lean'/(m+'.lean')).read_text('utf8')+'\n'+body(selected),selected
    selected=[t for k,i,priv,t in proofs if not priv]
    yield 'Public.lean','import Main\n'+body(selected),selected
expected=sorted('PROBE '+sha256(src.encode('utf8')).hexdigest()+'  '+path for path,src,_ in probes())
for text in (first,log):
    check(rows(text,'PROBE')==expected, 'reconstructed probe digests')
    for path,src,items in probes():
        h='PROBE '+sha256(src.encode('utf8')).hexdigest()+'  '+path+'\n'
        block=text.split(h,1)[1].split('\nexit=',1)[0]
        starts=[line.split()[0] for line in block.splitlines() if line and line[0].isalpha() and not line.startswith('min free MiB=')]
        expected_names=[name+'.{u}' if name in {t for m,i,v,t in proofs if m=='Green'} else name for name in items]
        check(starts==expected_names,'check outputs '+path)
    check(rows(text,'MODULE ORDER')==['MODULE ORDER '+' '.join(mods)],'build order')
    check(rows(text,'NAMED')==['NAMED '+str(len(proofs))],'named count')
check(receipt['UTC'][1] < json.loads((evidence/'receipt2.json').read_text('utf8'))['UTC'][0],'chronological order')
check(sha256((evidence/'parent.sha256').read_bytes()).hexdigest()==(evidence/'parent_lock.txt').read_text('ascii').strip(),'parent digest')
print('PASS reconstructed probes, check outputs, order, counts and parent digest')
