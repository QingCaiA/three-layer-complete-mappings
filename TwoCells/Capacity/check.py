"""Verify all included logs, matrix witnesses and frame regressions. Standard library only."""
import hashlib,sys,re,json,subprocess
from pathlib import Path
root=Path(__file__).resolve().parent
def sha(x):return hashlib.sha256(x.read_bytes()).hexdigest()
def ensure(v,label):
 if not v:raise ValueError(label)
def run(file,evidence):
 q=subprocess.run([sys.executable,'-B','-X','utf8',root/file],cwd=root,encoding='utf8',capture_output=True)
 ensure(not q.returncode and not q.stderr,(file,q.returncode,q.stderr[-600:]))
 z=json.loads(q.stdout);u=json.loads((root/'evidence'/evidence).read_text(encoding='utf-8-sig'))
 ensure(z==u,file)
 print('PASS',file)
 return z
if __name__=='__main__':
 manifest=root/'SHA256SUMS.txt'
 if manifest.exists():
  names=set()
  for row in manifest.read_text('utf8').splitlines():
   want,n=row.split('  ',1)
   f=(root/n).resolve()
   ensure(root in f.parents and n not in names and sha(f)==want,n)
   names.add(n)
  print('PASS',len(names),'hashes')
 t=run('compare.py','compare.json')
 r=run('R10/compare.py','matrix-compare.json')
 a=run('crosscheck.py','frames.json')
 b=run('R10/recheck.py','matrix.json')
 old=json.loads((root/'R10/witness.json').read_bytes())
 alt=json.loads((root/'R10/alternative.json').read_bytes())
 for i in b['secondChanged']:
  row='|'+'|'.join(map(str,[i,*[z[k][i] for k in ('F','P','S') for z in (old,alt)]]))+'|'
  ensure(row in (root/'联合代表表与R10.md').read_text('utf8'),row)
 for f in root.glob('*.md'):
  for link in re.findall(r'\]\(([^)]+)\)',f.read_text('utf8')):
   dest=(root/link.split('#')[0]).resolve()
   ensure(root in dest.parents and dest.is_file(),(f.name,link))
 print('PASS declarations',t['declarations'],r['declarations'],'cases',a['stats']['total'],'sums',b['new']['values'])

