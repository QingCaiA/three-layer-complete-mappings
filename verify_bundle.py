from pathlib import Path
import hashlib
root=Path(__file__).resolve().parent
seen=set()
for line in (root/'BUNDLE.sha256').read_text(encoding='utf8').splitlines():
    h,n=line.split('  ',1)
    p=(root/n).resolve()
    if n in seen or not p.is_relative_to(root) or p.is_symlink() or hashlib.sha256(p.read_bytes()).hexdigest()!=h:
        raise SystemExit('Bad file '+n)
    seen.add(n)
actual={p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file() and '__pycache__' not in p.parts}
if not seen or actual!=seen|{'BUNDLE.sha256'}:raise SystemExit('Inventory differs')
print('PASS',len(seen),'files checked. This is an integrity check only.')
