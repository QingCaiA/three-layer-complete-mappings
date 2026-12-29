"""Check proof body references. With --bin, inspect byte-matched objects in a new process."""
from pathlib import Path
from hashlib import sha256
import argparse, os, re, json, tempfile, subprocess, shutil
ap=argparse.ArgumentParser()
ap.add_argument("--bin",type=Path)
ap.add_argument("--objects",type=Path)
args=ap.parse_args()
root=Path(__file__).resolve().parent
ev=root/'evidence'
def require(value, msg):
    if not value: raise RuntimeError(msg)
def digest(p):return sha256(p.read_bytes()).hexdigest()
def data(r):return json.loads((ev/r/'receipt.json').read_text('utf8'))
a,b=map(data,('cleanA','cleanB'))
require(a['passed'] and a['objects']==b['objects'] and b['passed'],'object lock')
names=[l.split('\t')[2] for l in (ev/'cleanA/named.tsv').read_text('utf8').splitlines()[1:]
       if l.split('\t')[0] in a['new']]
text=(ev/'Trace.stdout').read_text('utf8')
require(not (ev/'Trace.stderr').read_bytes(),'error stream')
require(all(x.startswith(('THEOREM ','SCAN ')) for x in text.splitlines()),'unknown diagnostic')
seen=re.findall(r'^SCAN (\S+) \d+$',text,re.M)
require(seen==names and len(names)==len(set(names)),'body coverage')
refs={n:set() for n in names}
for t,r in re.findall(r'^THEOREM (\S+) (\S+)$',text,re.M):
    refs[t].add(r)
required={
 'Cell.result':'Cell.allPatches Cell.commonCell',
 'Cell.allPatches':'Cell.patchIff Cell.infiniteU Cell.infiniteV',
 'Cell.commonCell':'Cell.uniformCell',
 'Cell.uniformCell':'Cell.classification Cell.syncUniform Cell.largeLeft Cell.largeRight',
 'Cell.cross':'Cell.classification',
 'Cell.classification':'Cell.necessary Cell.finiteSuccess Cell.noMissLeft Cell.noMissRight',
 'Cell.finiteSuccess':'Cell.grant',
 'Cell.cut':'Bi.rawNecessary Floor.bridge',
 'Cell.grant':'Bi.frames Floor.bridge Bi.windowIff Cell.packing Cell.centerHall Cell.repairs Cell.realizeBoard',
 'Cell.hallSlots':'Bi.marriage',
 'Cell.centerHall':'Cell.hallSlots Cell.budget',
 'Cell.packing':'Cell.weakDiagonal',
 'Cell.realizeBoard':'Bi.fixedAbundant Bi.fixedRight Bi.allocate Cell.payPair',
 'Cell.patchIff':'Cell.footprint Floor.bridge Bi.windowIff Cell.readDeals Cell.redeemDeals',
 'Cell.redeemDeals':'Cell.realPay Cell.hallSlots',
 'Cell.forecast':'Cell.finiteCell Cell.folded Cell.misses',
 'Cell.originalFlip':'Cell.forecast',
 'Cell.relocatedFlip':'Cell.forecast',
}
for x,y in required.items():require(set(y.split())<=refs[x],(x,y,refs[x]))
def run(binpath,w,rebuild):
    lean=binpath.resolve()/'lean.exe'
    require(digest(lean)==a['tool']['lean'],'lean hash')
    env=dict(os.environ,LEAN_PATH=str(w),LEAN_NUM_THREADS='1')
    env.pop('LEAN_SRC_PATH',None)
    env.pop('LEAN_SYSROOT',None)
    flags=[lean,'-j1','-M4300','-DwarningAsError=true']
    for m,h in a['objects'].items():
        src=m+'.lean'
        require(digest(root/'Lean'/src)==a['source'][src],src)
        if rebuild:
            shutil.copyfile(root/'Lean'/src,w/src)
            r=subprocess.run(flags+['-o',m+'.olean',src],cwd=w,env=env,capture_output=True)
            require(not (r.returncode or r.stdout or r.stderr),m)
        require(digest(w/(m+'.olean'))==h,m)
    r=subprocess.run(flags+['--run',root/'Trace.lean',*names],cwd=w,env=env,capture_output=True)
    require(not (r.returncode or r.stderr) and r.stdout.decode('utf8').splitlines()==text.splitlines(),
            'trace output mismatch')
if args.bin:
    if args.objects:run(args.bin,args.objects.resolve(),False)
    else:
        with tempfile.TemporaryDirectory(prefix='celltrace_') as d:run(args.bin,Path(d),True)
print(json.dumps(dict(scanned=len(names),references_to_check=sum(len(x.split()) for x in required.values()),
      trace=digest(root/'Trace.lean'),log=digest(ev/'Trace.stdout'),objects=len(a['objects']),
      fresh_process=bool(args.bin),passed=True),indent=2))
