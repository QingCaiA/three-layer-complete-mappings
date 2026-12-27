"""Build the source-only project with Lean 4.36.0. All selected entry points are real imports."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import contextlib, argparse, os, re, shutil, subprocess, sys, tempfile, time, datetime
ROOT = Path(__file__).resolve().parent
PIN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
ALLOW = {'propext', 'Classical.choice', 'Quot.sound'}
BAN = re.compile(r'\b(?:axiom|sorry|admit|sorryAx|native_decide|ofReduce\w*|unsafe|extern|'
                 r'implemented_by|partial|run_cmd|run_tac|skipKernelTC|trustCompiler|'
                 r'opaque|nonrec|initialize|macro|elab|by_decide)\b|#(?:eval|reduce|run)')
# Memory monitor and replay protocol adapted from R41 (MIT, see LICENSE).
import json
from collections import defaultdict
ENTRY = 'Main'
REPORT = ROOT.parent/'验收'
BASE = {'Std','Init'}
FLAGS = ['lean','-j1','-M4300','-DwarningAsError=true']
VERSION = 'Lean (version 4.36.0, x86_64-w64-windows-gnu, commit '+PIN+', Release)'
TIME = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()

def ensure(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def log(s):
    print(s,flush=True)
    if record:
        record.write(s+'\n')
        record.flush()

def clone(f):
    data=(ROOT/f).read_bytes().replace(b'\r\n',b'\n')
    log(sha256(data).hexdigest()+'  '+f)
    (tmp/Path(f).name).write_bytes(data)
    return data.decode('utf8')

def free_mb():
    if os.name!='nt':return -1
    import ctypes
    data=(ctypes.c_ulonglong*8)()
    data[0]=64
    ensure(ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(data)), 'memory reading failed')
    return data[2]//1048576

def memory_mb(proc):
    if os.name!='nt':return -1
    import ctypes
    class Entries(ctypes.Structure):
        _fields_=[('size',ctypes.c_uint32),('faults',ctypes.c_uint32)]+[(k,ctypes.c_size_t)
           for k in ['PeakWorkingSet','WorkingSet','QPeakPaged','QPaged','QPeakNon','QNon','Pagefile','PeakPage','PrivateUsage']]
    info=Entries()
    info.size=ctypes.sizeof(info)
    if not ctypes.windll.psapi.GetProcessMemoryInfo(ctypes.c_void_p(int(proc._handle)),ctypes.byref(info),info.size):
        if proc.poll() is not None:return -1
        raise RuntimeError('process memory reading failed')
    return info.PrivateUsage//1048576

def call_monitored(cmd,wd,environment):
    initial=free_mb()
    low=initial
    high=-1
    with tempfile.TemporaryFile(dir=wd) as output:
        with subprocess.Popen(cmd,cwd=wd,env=environment,stdout=output,stderr=subprocess.STDOUT) as p:
            try:
                while p.poll() is None:
                    low=min(low,free_mb())
                    high=max(high,memory_mb(p))
                    if high>8192 or 0<=low<6150:
                        raise RuntimeError(f'memory guard, child private MiB={high} free MiB={low}')
                    try:p.wait(timeout=1)
                    except subprocess.TimeoutExpired:pass
            finally:
                if p.poll() is None:
                    p.terminate()
                    p.wait()
        output.seek(0)
        stream=output.read().decode('utf8').replace('\r\n','\n')
    return subprocess.CompletedProcess(cmd,p.returncode,stream),low,high


def guarded_run(cmd):
    target=10400 if '--run' in cmd or cmd[0]=='leanchecker' else 8150
    for attempt in range(1,31):
        waited=0
        avail=free_mb()
        while 0<=avail<target:
            if waited%60==0:
                log(f'WAIT free MiB={avail} want={target} elapsed={waited}')
            time.sleep(4)
            waited+=4
            avail=free_mb()
        try:
            return call_monitored(cmd,tmp,env)
        except RuntimeError as err:
            if not str(err).startswith('memory guard,') or 'child private MiB=' not in str(err):
                raise
            high=int(str(err).split('private MiB=')[1].split()[0])
            if high>8192:
                raise
            log(f'RETRY attempt={attempt} {err} same command, no output accepted')
            time.sleep(5)
    raise RuntimeError('memory retries exhausted')

def run(*cmd):
    log('> '+' '.join(cmd))
    start=time.monotonic()
    p,low,high=guarded_run(cmd)
    log(f'min free MiB={low} peak sampled private MiB={high}')
    s=p.stdout.strip()
    if s: log(s)
    log('exit=%d seconds=%.2f'%(p.returncode,time.monotonic()-start))
    ensure(not p.returncode and not re.search(r'\b(?:error|warning)(?:\([^)]*\))?:',s),'command failed')
    return s

def allowed(group):
    return {x.strip() for x in (group or '').split(',') if x.strip()}



def lf(p):
    return p.read_bytes().replace(b'\r\n',b'\n')

def digest(p):
    return sha256(lf(p)).hexdigest()

def save_once(p, text):
    with p.open('x',encoding='utf8',newline='\n') as f:
        f.write(text)

def inventory_bin(b):
    """Hash the actual release executables, runtime DLLs and the Std/Init/Lean import files."""
    lib = b.parent/'lib'/'lean'
    assets = {b/'lean.exe', b/'leanchecker.exe', *b.glob('*.dll')}
    for x in sorted(BASE | {'Lean'}):
        for pattern in ('*.olean*','*.ir'):
            assets.update((lib/x).rglob(pattern))
            assets.update(lib.glob(x+pattern[1:]))
    pairs = []
    for p in sorted(assets):
        with p.open('rb') as f:
            h=__import__('hashlib').file_digest(f,'sha256').hexdigest()
        pairs.append(f'{h}  {p.relative_to(b.parent).as_posix()}\n')
    return ''.join(pairs)

def comments_removed(src):
    # Strip nested Lean block comments and line comments without moving any declaration.
    def mask(m): return re.sub('[^\n]', ' ', m[0])
    while '/-' in src:
        src, n = re.subn(r'/-(?:(?!/-|-/).)*-/', mask, src, flags=re.S)
        ensure(n, 'unclosed block comment')
    return re.sub(r'--[^\n]*', '', src)

def scan(mod,src):
    masked=comments_removed(src)
    stack=[]
    named=[]
    imports=[]
    for i,s in enumerate(masked.splitlines(),1):
        t=s.strip()
        fail=f'{mod}:{i} unsupported source form: {t}'
        if not t: continue
        ensure(not BAN.search(t),fail)
        ensure(not re.search(r'\b(?:sorryAx|reduceBool|reduceNat|trustLevel|ofReduce\w*|'
                    r'builtin_initialize|unbox|implemented_by|axioms|axiom|syntax|macro_rules|'
                    r'declare_syntax_cat|elab_rules|macro|command_elab|extern|native_decide|'
                    r'skipKernelTC|trustCompiler|omit_proofs|unsafe|evalConst|run_elab|addDecl|'
                    r'debug|mkSorry|admit)\b|[+]native\b|#(?:print|check|eval|reduce|exit)', t),fail)
        if re.search(r'\bset_option\b',t):
            ensure(re.fullmatch(r'set_option (?:(?:maxHeartbeats|maxRecDepth) \d+|genCtorIdx false)(?: in)?',t),fail)
        if re.search(r'\bimport\b', t):
            imp=re.fullmatch(r'import +([a-zA-Z][a-zA-Z0-9_]*)', t)
            ensure(imp,fail)
            imports.append(imp[1])
        decl=re.sub(r'^(?:@\[.*?\]\s*)+','',t)
        if decl.startswith('noncomputable section'):
            decl=decl.removeprefix('noncomputable ')
        if decl.startswith('namespace '):
            stack.append(('namespace',decl.split()[1]))
        elif decl=='section' or decl.startswith('section '):
            stack.append(('section',decl.split()[1] if decl!='section' else ''))
        elif decl=='end' or decl.startswith('end '):
            ensure(stack,fail)
            kind,n=stack.pop()
            if decl!='end': ensure(n==decl.split()[1],fail)
        if re.search(r'\b(?:theorem|lemma)\b',decl):
            m=re.match(r'^(private +)?(?:theorem|lemma) +([^\s:{(]+)',decl)
            ensure(m,fail)
            ident=m[2]
            actual=ident[7:] if ident.startswith('_root_.') else '.'.join(
                [n for k,n in stack if k=='namespace']+[ident])
            named.append((mod,i,bool(m[1]),actual))
    ensure(len(imports)==len(set(imports)), f'duplicate import of {mod}')
    return imports,named

def inputs():
    mods=sorted(p.stem for p in ROOT.glob('*.lean'))
    ensure(ENTRY in mods and all(re.fullmatch('[A-Za-z][A-Za-z_0-9]*',m) and
        m not in BASE|{'Replay','Public','Lean'} for m in mods),'module names')
    allsrc={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*.lean')}
    ensure(allsrc=={m+'.lean' for m in mods}|{'audit/Replay.lean'}, 'unexpected Lean files')
    ensure((ROOT/'lean-toolchain').read_text(encoding='utf8').strip()=='leanprover/lean4:v4.36.0',
           'toolchain pin')
    sources={s:digest(ROOT/s) for s in sorted(allsrc|{'verify.py','lean-toolchain'})}
    deps={}
    named={}
    for m in mods:
        deps[m],named[m]=scan(m,(ROOT/(m+'.lean')).read_text(encoding='utf8'))
        ensure(set(deps[m])<=set(mods)|BASE,'out-of-scope dependency '+m)
    visiting=set()
    order=[]
    def visit(m):
        if m in order or m in BASE: return
        ensure(m not in visiting,'cyclic imports '+m)
        visiting.add(m)
        for n in deps[m]:visit(n)
        visiting.remove(m)
        order.append(m)
    visit(ENTRY)
    ensure(set(order)==set(mods),f'not reached by {ENTRY}: {set(mods)-set(order)}')
    ensure(any(not private for _,_,private,_ in named[ENTRY]),'missing public entry theorem')
    proofs=[t for m in order for t in named[m]]
    public=[n for _,_,p,n in proofs if not p]
    ensure(len(set(public))==len(public),'public name collision')
    return sources,order,proofs

def audit_text(source,mods,proofs,locked):
    def get(pattern):return re.findall('^'+pattern+'$',source,re.M)
    for name,h in locked.items():
        ensure(source.count(h+'  '+name+'\n')==1,'source digest '+name)
    ensure(VERSION in source and 'FAIL ' not in source and
           not re.search(r'\b(?:error|warning)(?:\([^)]*\))?:',source),'unclean log')
    expected=['lean --version']+[' '.join(FLAGS+[f'-o {m}.olean {m}.lean']) for m in mods]
    expected+=[' '.join(FLAGS+[f'--root=Private Private/{m}.lean']) for m in mods
              if any(private and k==m for k,_,private,_ in proofs)]
    expected+=[' '.join(FLAGS+['Public.lean']),
            'lean -j1 -M7400 -DwarningAsError=true --run Replay.lean '+ENTRY+' '+' '.join(mods),
            'leanchecker --fresh --verbose '+ENTRY]
    ensure(get(r'> (.+)')==expected,'command sequence')
    ensure(get(r'exit=(-?\d+) seconds=\d+\.\d+')==['0']*len(expected),'exit sequence')
    ensure(get(r'replaying (\S+) with --fresh')==[ENTRY],'official fresh replay')
    rows=get(r'AX (\S+) (.+) #\[([^\]]*)\]')
    thms=get(r'THM (\S+) (.+) #\[([^\]]*)\]')
    replays=get(r'REPLAY (.+)')
    copies=get(r'RECHECK (\S+) (.+)')
    prints=get(r"'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
    module_sizes=get(r'MODULE (\S+) (\d+)')
    ensure(len(module_sizes)==len(mods) and {s for s,_ in module_sizes}==set(mods),
           'wrong module coverage')
    counts=Counter(m for m,_,_ in rows)
    ensure(all(counts[m]==int(k) for m,k in module_sizes),'module data counts')
    ensure(len({(m,n) for m,n,_ in rows})==len(rows),'intra-module duplicate')
    ensure(Counter(thms)<=Counter(rows),'theorem coverage')
    sites=defaultdict(list)
    for m,n,a in rows:
        ensure(allowed(a)<=ALLOW,'forbidden axiom '+n)
        sites[n].append(m)
    ensure(Counter(replays)==Counter(sites.keys()),'distinct replay mismatch')
    ensure(Counter(copies)==Counter((m,n) for n,ms in sites.items() for m in ms[1:]),
           'physical copy mismatch')
    ensure(len(replays)+len(copies)==len(rows),'total replay count')
    ensure(get(r'DELTA (\d+)')==[str(len(replays))],'base delta')
    ensure(get(r'PASS modules=(\d+) entries=(\d+) replayed=(\d+)')==
           [(str(len(mods)),str(len(rows)),str(len(rows)))],'kernel count')
    indices=['module\tline\tvisibility\tsource_name\tkernel_name\taxioms']
    names=[]
    for m,i,priv,n in proofs:
        found=[(nm,allowed(a)) for k,nm,a in thms if k==m and (
                (priv and nm.startswith('_private.'+m+'.') and nm.endswith('.'+n)) or
                (not priv and nm==n))]
        ensure(len(found)==1,'missing or ambiguous theorem '+m+'.'+n)
        nm,ax=found[0]
        names.append(nm)
        ensure([allowed(a) for x,a in prints if x==nm]==[ax],'printed axioms mismatch '+nm)
        indices.append('\t'.join([m,str(i),'private' if priv else 'public',n,nm,','.join(sorted(ax))]))
    ensure(Counter(names)==Counter(n for n,_ in prints),'printed theorem coverage')
    manifest=''.join(m+'\t'+n+'\t'+','.join(sorted(allowed(a)))+'\n' for m,n,a in sorted(rows))
    dup='name\tfirst_module\textra_module\n'+''.join(
        f'{n}\t{sites[n][0]}\t{m}\n' for m,n in sorted(copies))
    mem=get(r'min free MiB=(\d+) peak sampled private MiB=(\d+)')
    private=sum(int(p) for _,_,p,_ in proofs)
    ensure(len(mem)==len(expected),'memory record count')
    summary=dict(entry=ENTRY,entry_theorems=[n for k,_,p,n in proofs if k==ENTRY and not p],
       lean_commit=PIN,modules=len(mods),build_order=mods,named=len(names),
       public=len(names)-private,private=private,physical=len(rows),unique=len(replays),
       extra_copies=len(copies),theorems_including_generated=len(thms),
       transitive_axioms=sorted({x for _,_,a in rows for x in allowed(a)}),
       inventory_sha256=sha256(manifest.encode()).hexdigest(),
       sampled_min_free_MiB=min(int(x) for x,_ in mem),
       sampled_peak_private_MiB=max(int(y) for _,y in mem))
    return summary,manifest,'\n'.join(indices)+'\n',dup


def receipt(path,locked,mods,proofs):
    text=path.read_text(encoding='utf8')
    summary,manifest,names,extra=audit_text(text,mods,proofs,locked)
    ensure(len(re.findall(r'^UTC .+',text,re.M))==2 and text.endswith('PASS full project\n'),
           'incomplete transcript')
    ensure('BINARY PIN '+digest(ROOT/'toolchain.sha256')+'\n' in text,'binary pin drift')
    ensure('INVENTORY '+summary['inventory_sha256']+'\n' in text,'manifest hash')
    ensure((ROOT/'inventory.tsv').read_text(encoding='utf8')==manifest,'inventory drift')
    ensure((ROOT/'inputs.sha256').read_text(encoding='utf8')==
        ''.join(f'{h}  {name}\n' for name,h in locked.items()),'inputs drift')
    summary.update(status='PASS',log_lf=digest(path),pinned_lean_files=digest(ROOT/'toolchain.sha256'),
        UTC=re.findall(r'^UTC (.+)$',text,re.M),source_lock=digest(ROOT/'inputs.sha256'))
    return {'具名定理索引.tsv':names,'同名副本.tsv':extra,
       'receipt.json':json.dumps(summary,indent=2,ensure_ascii=False)+'\n'}

def verify():
    log('UTC '+TIME())
    log('Isolated empty temporary build. LF-normalized SHA-256. Lean threads 1.')
    ensure(not list(tmp.iterdir()),'scratch not empty')
    locked,mods,proofs=inputs()
    pins={ROOT/'inputs.sha256':''.join(f'{h}  {name}\n' for name,h in locked.items())}
    ensure(all(p.exists()!=args.freeze for p in [*pins,ROOT/'inventory.tsv',ROOT/'toolchain.sha256']),
           'missing or conflicting frozen manifests')
    for p,h in locked.items():
        if p=='verify.py': log(h+'  '+p)
        else: ensure(sha256(clone(p).encode()).hexdigest()==h,'source changed '+p)
    log('MODULE ORDER '+' '.join(mods))
    if not args.freeze:
        for p,val in pins.items():ensure(p.read_text(encoding='utf8')==val,'input lock mismatch')
    binaries=inventory_bin(bindir)
    log('BINARY PIN '+sha256(binaries.encode()).hexdigest())
    if not args.freeze:
        ensure((ROOT/'toolchain.sha256').read_text(encoding='utf8')==binaries,'binary lock mismatch')
    pins[ROOT/'toolchain.sha256']=binaries
    ensure(run('lean','--version')==VERSION,'compiler version mismatch')
    for m in mods:
        run(*FLAGS,'-o',m+'.olean',m+'.lean')
    (tmp/'Private').mkdir()
    def form(ns):return ''.join('#check '+n+'\n#print axioms '+n+'\n' for n in ns)
    for m in mods:
        selected=[n for k,_,priv,n in proofs if k==m and priv]
        if selected:
            p=f'Private/{m}.lean'
            extra=(tmp/(m+'.lean')).read_text(encoding='utf8')+'\n'+form(selected)
            save_once(tmp/p,extra)
            log('PROBE '+digest(tmp/p)+'  '+p)
            run(*FLAGS,'--root=Private',p)
    public='import '+ENTRY+'\n'+form(n for _,_,priv,n in proofs if not priv)
    save_once(tmp/'Public.lean',public)
    log('PROBE '+digest(tmp/'Public.lean')+'  Public.lean')
    run(*FLAGS,'Public.lean')
    run('lean','-j1','-M7400','-DwarningAsError=true','--run','Replay.lean',ENTRY,*mods)
    run('leanchecker','--fresh','--verbose',ENTRY)
    summary,manifest,_,_=audit_text(args.log.read_text(encoding='utf8'),mods,proofs,locked)
    pins[ROOT/'inventory.tsv']=manifest
    ensure(inputs()==(locked,mods,proofs),'source drift')
    for p,value in pins.items():
        if args.freeze:save_once(p,value)
        ensure(p.read_text(encoding='utf8')==value,'inventory drift: '+p.name)
    log('INVENTORY '+summary['inventory_sha256'])
    log('NAMED '+str(len(proofs)))
    log('UTC '+TIME())
    log('PASS full project')
    reports=receipt(args.log,locked,mods,proofs)
    if args.freeze:
        for n,txt in reports.items():save_once(REPORT/n,txt)
    print(reports['receipt.json'])

if __name__=='__main__':
    sys.stdout.reconfigure(encoding='utf8')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bin',type=Path,help='pinned Lean distribution bin directory')
    parser.add_argument('--log',type=Path,help='new output log file')
    parser.add_argument('--build',type=Path,help='new, empty scratch directory outside Lean/')
    parser.add_argument('--freeze',action='store_true',help='only for the first complete acceptance')
    parser.add_argument('--check-record',action='store_true',help='offline audit of frozen log and records')
    args=parser.parse_args()
    if args.check_record:
        ensure(not args.freeze and not args.log and not args.build,'unexpected arguments')
        evidence=receipt(REPORT/'clean.txt',*inputs())
        for name,txt in evidence.items():
            ensure((REPORT/name).read_text(encoding='utf8')==txt,'record mismatch '+name)
        print(evidence['receipt.json'])
        sys.exit(0)
    ensure(args.bin and args.build and args.log,'--bin, --build and --log required')
    if args.freeze:
        ensure(args.log.resolve()==REPORT/'clean.txt','use --log outputs/验收/clean.txt for freeze')
        ensure(all(not (REPORT/f).exists() for f in ['receipt.json','具名定理索引.tsv','同名副本.tsv']),
               'evidence already exists')
    bindir=args.bin.resolve()
    ensure((bindir/'lean.exe').is_file() and (bindir/'leanchecker.exe').is_file(),'missing Lean')
    tmp=args.build.resolve()
    ensure(not tmp.is_relative_to(ROOT),'scratch must be outside Lean')
    ensure(not args.log.resolve().is_relative_to(tmp),'log inside build')
    args.log.parent.mkdir(parents=True,exist_ok=True)
    tmp.mkdir()
    env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_', 'LAKE_'))}
    env.update(LEAN_PATH=str(tmp),LEAN_NUM_THREADS='1',PATH=str(bindir)+os.pathsep+env['PATH'])
    os.environ['PATH']=env['PATH']
    for tool in ('lean','leanchecker'):
        ensure(Path(shutil.which(tool,path=env['PATH'])).resolve().parent==bindir,'tool path mismatch')
    with args.log.open('x',encoding='utf8',newline='\n') as record:
        try:verify()
        except Exception as e:
            log('FAIL '+str(e))
            raise

