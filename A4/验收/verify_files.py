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

def digest(p):return sha256(p.read_bytes()).hexdigest()
check(receipt['pinned_lean_files']==(evidence/'pretool.sha256').read_text('ascii').strip()
    =='9f479da1ca1612222259abfd8f590a785dbdfb2dc72e29b63b156c773c4302f2','pretool')
check(receipt['source_lock']=='7b5693fa080aa081493ace2b19d2be0b83d01e4c92c7005d61b98ad3508ed07c','release pin')
check(receipt['entry']=='Main' and 'Research.unifiedThreeLayers' in receipt['entry_theorems'],'entry')
check(len(mods)==108 and len(proofs)==741 and receipt['private']==83,'coverage')
check(all(f'Lean/{m}.lean' in names for m in mods),'all source modules hashed')
check(all(str(p.relative_to(base).as_posix()) in names for tree in [base/'Lean',evidence]
          for p in tree.rglob('*') if p.is_file()),'unlisted evidence')
check(not any(n.endswith(('.olean','.ir','.pyc')) for n in names),'source only')
original=set()
for label,exp,count in [('A','fd9404b1e3b2eca13f735cb555d79074fefce549b714b6d2bcac66f38ae44579',47),
                        ('B','02db036cfaf57ce9c349bcdc6c6223967c83d2dba5eda6defdcbf8d5dcec2103',45)]:
    parent=evidence/('parent'+label+'.sha256')
    check(digest(parent)==exp,'parent manifest '+label)
    index={n:h for h,n in (line.split('  ',1) for line in parent.read_text('utf8').splitlines())}
    total=0
    for path,sha in index.items():
        actual=path
        if path.startswith('Lean/') and path.endswith('.lean') and '/audit/' not in path:
            total+=1
            if path=='Lean/Main.lean':actual='Lean/Parent'+label+'.lean'
            original.add(actual)
        elif path.startswith('验收/') and path.split('/')[1] in ['receipt.json','receipt2.json','旧材料核对.tsv']:
            actual='验收/parent'+label+'-'+path.split('/')[1].replace('旧材料核对','history')
        elif path not in {'Lean/verify.py','Lean/audit/Replay.lean','Lean/lean-toolchain','Lean/toolchain.sha256','Lean/LICENSE'} and not (
            path.startswith('验收/') and path.endswith(('.py','.json')) and path!='验收/verify_files.py'):continue
        check(actual in names and digest(base/actual)==sha,'inherited '+actual)
    check(total==count,'module count '+label)
    for f,logname in [('receipt.json','clean.txt'),('receipt2.json','rebuild.txt')]:
        p=json.loads((evidence/('parent'+label+'-'+f)).read_text('utf8'))
        check(p['status']=='PASS' and p['modules']==count and p['log_lf']==index['验收/'+logname]
            and p['source_lock']==index['Lean/inputs.sha256'] and p['inventory_sha256']==index['Lean/inventory.tsv']
            and p['pinned_lean_files']==receipt['pinned_lean_files'],'historical receipt '+label)
check(len(original)==74 and len([k for k,_,_,_ in proofs if 'Lean/'+k+'.lean' not in original])==211,'new coverage')
print('PASS all parent modules and inherited checks, toolchain, receipts and prefreeze')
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
        check(len(re.findall('^'+re.escape(t)+r'(?=\s|\.\{)',transcript,re.M))==sum(name==t for _,_,_,name in proofs),'#check '+t)
    check('MODULE ORDER '+' '.join(mods)+'\n' in transcript,'order')
    check('NAMED '+str(len(proofs))+'\n' in transcript,'proof count')
    check('Isolated empty temporary build.' in transcript,'empty directory guard')
    check(all(0<=int(peak)<=8192 and int(free)>=6150 for free,peak in re.findall(
        r'^min free MiB=(\d+) peak sampled private MiB=(\d+)$',transcript,re.M)),'memory')
for m in mods:
    text=audit['comments_removed']((base/'Lean'/(m+'.lean')).read_text('utf8'))
    check(not re.search(r'\bby\s+decide\b(?!\s+\+kernel)',text),m+' finite proof')
print('PASS reconstructed probes, every printed type, locks and memory guards')
for key in ['check_cut','check_routes','check_unified','check_samples']:
    expected=json.loads((evidence/(key+'.json')).read_text(encoding='utf8'))
    check(expected['status']=='PASS' and json.loads(run('验收/'+key+'.py'))==expected,key)
    print('PASS',key)
for name in ['crosscheck','window_test']:
    check(json.loads(run('验收/'+name+'.py'))==json.loads((evidence/(name+'.json')).read_text(encoding='utf8')),name+' comparison')
    print('PASS',name)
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

check(receipt['transitive_axioms']==['Classical.choice','Quot.sound','propext'],'allowed axioms')
check(receipt['physical']==receipt['unique']+receipt['extra_copies'],'copies')
for m,i,priv,t in proofs:
    check(f'[{t}](Lean/{m}.lean#L{i})' in report,'theorem link '+t)
check(rows(first,'>')==rows(log,'>'),'commands')
def probe_output(text):
    for path,src,items in probes():
        h='PROBE '+sha256(src.encode('utf8')).hexdigest()+'  '+path+'\n'
        block=text.split(h,1)[1].split('\nexit=',1)[0].splitlines()
        yield path,[s for s in block if not s.startswith('min free MiB=')]
check(list(probe_output(first))==list(probe_output(log)),'printed types and axioms')
check((receipt['physical'],receipt['unique'],receipt['extra_copies'],
       receipt['theorems_including_generated'])==(2377,2265,112,1743),'all physical entries')
check(receipt['inventory_sha256']=='57de2719bbe7b9fc60bce696dd9724d047e5377930896378decd6860cc14f5e7','inventory pin')
print('PASS reconstructed probes, check outputs, order, counts, links and both parents')
