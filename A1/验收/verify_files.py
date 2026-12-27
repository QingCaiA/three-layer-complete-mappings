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
