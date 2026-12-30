#!/usr/bin/env python3
"""Build the source closure in its recorded import order, then independently
replay project declarations in a fresh trust-zero Lean kernel. Does not fetch
a toolchain or overwrite the supplied sources. Run inside 'lake env'."""
from pathlib import Path
import hashlib, json, os, resource, subprocess, sys
p=Path(__file__).resolve().parent
os.chdir(p)
def sha(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def check(ok,msg):
 if not ok: raise RuntimeError(msg)
manifest=json.loads(Path('source-order.json').read_text())
lean=os.environ.get('LEAN','lean')
check('version 4.19.0' in subprocess.check_output([lean,'--version'],text=True),'Requires Lean 4.19.0')
env=dict(os.environ,LEAN_PATH=os.pathsep.join((str(p/'build'),os.environ.get('LEAN_PATH',''))))
soft,hard=resource.getrlimit(resource.RLIMIT_STACK)
resource.setrlimit(resource.RLIMIT_STACK,(128*1024**2 if hard<0 else min(128*1024**2,hard),hard))
Path('build').mkdir(exist_ok=True); rows=[]
for i,entry in enumerate(manifest):
 mod=entry['module']; src=Path('source',*mod.split('.')).with_suffix('.lean'); bin=Path('build',*mod.split('.')).with_suffix('.olean')
 check(sha(src)==entry['sha256'],f'source hash mismatch: {src}')
 bin.parent.mkdir(parents=True,exist_ok=True)
 if '--resume' not in sys.argv or not bin.exists():
  print(f'Compile {i+1}/{len(manifest)} {mod}',flush=True)
  subprocess.run([lean,'--root=source','-j','1','-s','131072','-o',str(bin),str(src)],env=env,check=True)
 rows.append(f'{mod}\t{bin.resolve()}\n')
Path('build/plan.tsv').write_text(''.join(rows))
subprocess.run([lean,'-j','1','-s','131072','--run','audit/DefectSignedDeterminantStreamAudit.lean','build/plan.tsv'],env=env,check=True)
