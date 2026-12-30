"""Rebuild and replay the two-cell dependency closure on Lean 4.36.0."""
from pathlib import Path
from hashlib import sha256
import argparse, json, os, re, shutil, subprocess, tempfile, time, sys, platform, ctypes
ap=argparse.ArgumentParser()
ap.add_argument('--bin',required=True,type=Path)
ap.add_argument('--out',required=True,type=Path)
a=ap.parse_args()
o=a.out.resolve()
o.mkdir(parents=True,exist_ok=False)
root=Path(__file__).resolve().parent
b=a.bin.resolve()
windows=os.name=='nt'
exe='.exe' if windows else ''
parents=json.loads((root/'parents.json').read_text('utf8'))
new=['DoubleHall', 'Team', 'Layout', 'Bands', 'Spare', 'TwoBounds', 'Capacity2', 'TwoCells', 'MixedFamily']
mods=[Path(x).stem for x in parents]+new
named=['Bi.windowIff', 'Bi.frames', 'Bi.rawNecessary', 'Bi.fixedRight', 'Bi.fixedAbundant', 'Bi.marriage', 'Bi.withoutGaps', 'Bi.horizontalIff', 'Bi.Mirror.finiteCM', 'Bi.Single.tail', 'Bi.allocate', 'Floor.bridge', 'Bi.Mirror.duality', 'Bi.fewGaps', 'Bi.selfReach', 'Cell.Sz.rel', 'Cell.Sz.sub', 'Cell.Sz.eq', 'Cell.Sz.pos', 'Cell.Sz.one', 'Cell.Sz.part', 'Cell.Sz.rest', 'Cell.Sz.someSub', 'Cell.Sz.join', 'Cell.Sz.extra', 'Cell.Sz.empty', 'Cell.Sz.range', 'Cell.Sz.map', 'Cell.Sz.compare', 'Cell.Sz.embed', 'Cell.Sz.rect', 'Cell.sizeNat', 'Cell.Sz.bound', 'Cell.labels', 'Cell.Sz.select', 'Cell.vacant', 'Cell.lc', 'Cell.rc', 'Cell.putPick', 'Cell.exchangeSlot', 'Cell.weakDiagonal', 'Cell.areaSize', 'Cell.slotSize', 'Cell.index_inj', 'Cell.number_inj', 'Cell.rectCost', 'Cell.budget', 'Cell.hallSlots', 'Cell.centerHall', 'Cell.emptyPack', 'Cell.packing', 'Cell.endIff', 'Cell.Border.support', 'Cell.Shape.border', 'Cell.Shape.exactAxes', 'Cell.invariance', 'Cell.boundary', 'Cell.sealedAxes', 'Cell.activeAxes', 'Cell.touches', 'Cell.cut', 'Cell.arith', 'Cell.necessary', 'Cell.twoBills', 'Cell.sumBills', 'Cell.repairs', 'Cell.addr_inj', 'Cell.middle_inj', 'Cell.booked_unique', 'Cell.use_unique', 'Cell.Bank.allow', 'Cell.realPay', 'Cell.payPair', 'Cell.realizeBoard', 'Cell.grant', 'Cell.finiteSuccess', 'Cell.finiteCell', 'Cell.noMissLeft', 'Cell.noMissRight', 'Cell.unboundedSizes', 'Cell.classification', 'Cell.syncUniform', 'Cell.uniformTight', 'Cell.largeRight', 'Cell.largeLeft', 'Cell.uniformCell', 'Cell.commonCell', 'Cell.cross', 'Cell.sing', 'Cell.folded', 'Cell.misses', 'Cell.forecast', 'Cell.originalFlip', 'Cell.relocatedFlip', 'Cell.footprint', 'Cell.topSame', 'Cell.splitDeal', 'Cell.readDeals', 'Cell.cannotBank', 'Cell.claimUnique', 'Cell.redeemDeals', 'Cell.patchIff', 'Cell.patchSeal', 'Cell.infiniteV', 'Cell.infiniteU', 'Cell.allPatches', 'Cell.result']
defs=['Layers.HasCM', 'Bi.Act', 'Bi.Law', 'Bi.Hit', 'Bi.MissEnd', 'Bi.Many', 'Bi.ManyR', 'Bi.UniformL', 'Bi.UniformR', 'Bi.Window.Common', 'Floor.mul', 'Bi.Frame', 'Bi.RawBox', 'Cell.Sz', 'Cell.EndHit', 'Cell.U', 'Cell.V', 'Cell.Shape', 'Cell.bonus', 'Cell.Test', 'Cell.Pack', 'Cell.Bills', 'Cell.Patch', 'Cell.First', 'Cell.Last', 'Cell.Loose', 'Cell.Free', 'Cell.Solo', 'Cell.Hard', 'Cell.Deals', 'Cell.Rectangles', 'Cell.Certificate', 'Cell.CheckPatch', 'Cell.stripped', 'Cell.folds']
named+=['Two.rectDouble', 'Two.costPair', 'Two.lost', 'Two.doubleHall', 'Two.arrange', 'Two.singleSubset', 'Two.distribute', 'Two.rectanglesOf', 'Two.clearTeam', 'Two.domSz', 'Two.limits', 'Two.surj', 'Two.thin', 'Two.deploy', 'Two.turns', 'Two.turnBound', 'Two.colors', 'Two.gap', 'Two.bands', 'Two.occ', 'Two.same', 'Two.flat', 'Two.hitOcc', 'Two.outIn', 'Two.outNe', 'Two.disjoint', 'Two.spare', 'Two.Shape.patch', 'Two.Shape.turn', 'Two.Shape.swap', 'Two.outsideX', 'Two.outsideY', 'Two.uniforms', 'Two.rightFixed', 'Two.leftFixed', 'Two.paired', 'Two.extend', 'Two.boundL', 'Two.boundR', 'Two.crossBound', 'Two.sumFlip', 'Two.Test.swap', 'Two.Caps.swap', 'Two.caps', 'Two.ordinary', 'Two.mixed', 'Two.create', 'Two.coreSize', 'Two.ample', 'Two.oriented', 'Two.finite', 'Two.result', 'Two.compatible', 'Two.threshold', 'Two.borderline']
defs+=['Two.Lines', 'Two.Limit', 'Two.Total', 'Two.Map2', 'Two.Plan', 'Two.Saved', 'Two.AtMost', 'Two.Caps', 'Two.Shape', 'Two.X0', 'Two.Y0', 'Two.weight', 'Two.sum', 'Two.Test', 'Two.Check', 'Two.Criterion', 'Two.mix', 'Two.fold']
entry='MixedFamily'
allow={'propext','Classical.choice','Quot.sound'}
def check(test,msg):
    if not test: raise RuntimeError(msg)
def digest(p):
    with p.open('rb') as f:
        h=sha256()
        while chunk:=f.read(1024*1024): h.update(chunk)
        return h.hexdigest()
def verify_base():
    lib=b.parent/'lib'/'lean'
    files=[b/('lean'+exe),b/('leanchecker'+exe),*b.glob('*.dll')]
    files+=sorted(p for p in lib.rglob('*') if p.is_file() and
                  p.suffix in {'.olean','.private','.server','.ir','.sig'})
    actual={p.relative_to(b.parent).as_posix():digest(p) for p in sorted(files)}
    lock=root/'lean-lock.json'
    check(actual==json.loads(lock.read_text(encoding='utf8')), 'distribution mismatch')
    return {'files':len(files),'sha256':digest(lock)}
def write(p,z):p.write_text(json.dumps(z,indent=2,ensure_ascii=False),encoding='utf8')
def mem():
    if not windows:return 1000000
    buf=(ctypes.c_ulonglong*8)()
    buf[0]=64
    check(ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(buf)),'memory status')
    return buf[2]//1048576
receipt=dict(version=1,platform=platform.platform(),tool={n:digest(b/(n+exe)) for n in ['lean','leanchecker']},
             source={},objects={},commands=[])
check(len(mods)==len(set(mods)) and set(mods)=={f.stem for f in (root/'Lean').glob('*.lean')},'module list')
check(all(digest(root/'Lean'/n)==v['sha256'] for n,v in parents.items()),'inherited file')
receipt.update(distribution=verify_base(),parent_lock=digest(root/'parents.json'),verifier=digest(root/'verify.py'),new=new)

env=os.environ.copy()
env['PATH']=str(b)+os.pathsep+env['PATH']
env['LEAN_NUM_THREADS']='1'
env.pop('LEAN_SRC_PATH',None)
for k in ('LEAN_SYSROOT','LEAN_OPTIONS','LEAN_OPTS','LEAN_ABORT_ON_PANIC'): env.pop(k,None)
def run(tag,cmd):
    first=time.monotonic()
    while mem()<3850:
        if time.monotonic()-first>900: raise RuntimeError('memory pressure')
        time.sleep(3)
    print(tag,flush=True)
    t=time.monotonic()
    with (o/(tag+'.stdout')).open('wb') as out,(o/(tag+'.stderr')).open('wb') as err:
        proc=subprocess.Popen([str(b/(cmd[0]+exe)),*cmd[1:]],cwd=w,env=env,
          stdout=out,stderr=err,stdin=subprocess.DEVNULL)
        avail=mem()
        while proc.poll() is None:
            avail=min(avail,mem())
            if avail<2050 or time.monotonic()-t>1200:
                proc.terminate()
                proc.wait()
                raise RuntimeError('low memory or timeout')
            time.sleep(.1)
    so,se=[(o/(tag+'.'+name)).read_bytes() for name in ['stdout','stderr']]
    receipt['commands'].append(dict(tag=tag,cmd=cmd,exit=proc.returncode,seconds=round(time.monotonic()-t,3),
        stderr_bytes=len(se),stdout_sha256=sha256(so).hexdigest(),stderr_sha256=sha256(se).hexdigest(),
        sampled_free_min_mib=avail if windows else None))
    write(o/'receipt.json',receipt)
    s=so.decode('utf8').replace('\r','')
    # A module name, never a diagnostic. Keep all other lines and both raw streams.
    diagnostics=s.replace('BASE Std.Http.Protocol.H1.Error\n','') if tag=='Replay' else s
    check(not so or tag in ('version','Audit','Replay','leanchecker'),f'{tag} unexpected output {s[-750:]}')
    check(proc.returncode==0 and not se and not re.search(r'(?im)\b(error|warning|panic|failed|exception|sorry|admit|unreachable|mismatch)\b',diagnostics),
        f'{tag} failed, inspect both streams\n{s[-600:]}\n{se[-600:]!r}')
    return s
with tempfile.TemporaryDirectory(prefix='clean_',dir=o) as wd:
    w=Path(wd)
    env['LEAN_PATH']=str(w)
    env.update(TMP=str(w),TEMP=str(w),TMPDIR=str(w))
    check(not list(w.iterdir()),'not clean')
    for m in mods:
        src=root/'Lean'/(m+'.lean')
        txt=src.read_text(encoding='utf8')
        code=re.sub(r'/-.*?-/|--[^\n]*','',txt,flags=re.S)
        for line in code.splitlines():
            if 'set_option' in line:
                check(m in ('Grid','Model','FiniteBase') and line.strip()=='set_option genCtorIdx false in',m)
        code=code.replace('set_option genCtorIdx false in','')
        check(not re.search(r'\b(skipKernelTC|trustCompiler|axiom|unsafe|extern|partial|opaque|sorry|sorryAx|admit|ofReduce\w*|run_tac|run_cmd|native_decide|macro|elab|implemented_by|initialize|set_option)\b|#',code),m)
        check(set(re.findall(r'^import\s+(\w+)',txt,re.M)) <= {'Std',*mods[:mods.index(m)]},'import order')
        receipt['source'][src.name]=digest(src)
        shutil.copyfile(src,w/src.name)
    shutil.copyfile(root/'Replay.lean',w/'Replay.lean')
    receipt['source']['Replay.lean']=digest(w/'Replay.lean')
    ver=run('version',['lean','--version']).strip()
    check('4.36.0,' in ver and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in ver,'Lean version')
    receipt['lean']=ver
    flags=['lean','-j1','-M4300','-DwarningAsError=true']
    for m in mods:
        run(m,flags+['-o',m+'.olean',m+'.lean'])
        receipt['objects'][m]=digest(w/(m+'.olean'))
    audit='import '+entry+'\n'+''.join('#check '+n+'\n#print axioms '+n+'\n' for n in named)
    audit += ''.join('#print '+n+'\n' for n in defs)
    receipt['definitions']=defs
    (w/'Audit.lean').write_text(audit,encoding='utf8')
    probe=run('Audit',flags+['Audit.lean'])
    for n in named:
        check("'"+n+"' depends on axioms:" in probe or "'"+n+"' does not depend on any axioms" in probe,n)
    shutil.copyfile(w/'Audit.lean',o/'Audit.lean')
    rep=run('Replay',['lean','-j1','-M7400','-DwarningAsError=true']+['--run','Replay.lean',entry,*mods])
    base=re.findall(r'^BASE (.+)$',rep,re.M)
    check(len(base)==len(set(base))>0 and not set(base).intersection(mods),'external base')
    receipt['base_count']=len(base)
    rows=re.findall(r'^AX (\S+) (.+) #\[([^\]]*)\]$',rep,re.M)
    check({m for m,n,t in rows}==set(mods) and len(rows)==len({(m,n) for m,n,t in rows}),'modules')
    bymod={m:int(n) for m,n in re.findall(r'^MODULE (\S+) (\d+)$',rep,re.M)}
    check(bymod=={m:sum(a==m for a,_,_ in rows) for m in mods},'counts')
    hand=[]
    for m in mods:
        for i,line in enumerate((w/(m+'.lean')).read_text('utf8').splitlines(),1):
            mt=re.match(r'^(?:@\[simp\] )?(private )?(?:theorem|lemma) (\S+)',line)
            if mt:
                name=mt[2]
                found=[(n,t) for a,n,t in rows if a==m and (n==name or n.endswith('.'+name)) and ('THM '+a+' '+n+' #[' in rep)]
                if len(found)>1:found=[(n,t) for n,t in found if ('_private.' in n)==bool(mt[1])]
                check(len(found)==1 or m not in new,(m,i,name,found))
                if len(found)==1:
                    n,t=found[0]
                    if m in new and not mt[1]:check(n in named,('unprobed',n))
                    hand.append(f'{m}\t{i}\t{n}\t{t}')
    (o/'named.tsv').write_text('module\tline\tname\taxioms\n'+'\n'.join(hand)+'\n','utf8')
    ax={k.strip() for m,n,t in rows for k in t.split(',') if k.strip()}
    check(ax<=allow,'axiom set')
    checked=len(re.findall(r'^(?:REPLAY|RECHECK) ',rep,re.M))
    thms=len(re.findall(r'^THM ',rep,re.M))
    from collections import Counter
    repeats, seen = [], set()
    for m,n,t in rows:
        if n in seen: repeats.append((m,n))
        seen.add(n)
    distinct=re.findall(r'^REPLAY (.+)$',rep,re.M)
    extra=re.findall(r'^RECHECK (\S+) (.+)$',rep,re.M)
    check(len(distinct)==len(seen) and set(distinct)==seen and extra==repeats,'physical coverage')
    check(Counter(n for m,n,t in rows)==Counter(distinct)+Counter(n for _,n in extra),'multiplicity')
    check(checked==len(rows)>0 and f'PASS modules={len(mods)} entries={checked} replayed={checked}' in rep,'replay')
    check(set(named+defs).issubset({n for m,n,t in rows}),'probe coverage')
    fresh=run('leanchecker',['leanchecker','--fresh','--verbose',entry])
    check('replaying '+entry+' with --fresh' in fresh,'fresh checker')
    receipt['counts']={m:sum(a==m for a,_,_ in rows) for m in mods}
    check(receipt['distribution']==verify_base(),'dependency changed')
    receipt.update(passed=True,modules=len(mods),declarations=checked,theorems=thms,
             ax=sorted(ax),probes=len(named))
    write(o/'receipt.json',receipt)
    print('PASS',len(mods),checked,thms,sorted(ax))
