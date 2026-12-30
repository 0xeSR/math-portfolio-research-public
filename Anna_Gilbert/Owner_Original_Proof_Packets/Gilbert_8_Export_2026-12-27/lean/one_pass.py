"""Optional independent Lean run with Mathlib as the sole imported module."""
from pathlib import Path
from graphlib import TopologicalSorter
import argparse, os, re, shutil, subprocess, sys, tempfile

def merged():
    src = {p.stem:p.read_text() for p in sorted(Path('.').glob('*.lean'))}
    deps = {k:sorted(set(re.findall(r'^import (\w+)',s,re.M))-{'Mathlib'}) for k,s in src.items()}
    if set(deps['Audit']) != src.keys()-{'Audit'}:
        sys.exit('Audit does not cover the entire project')
    pieces=['import Mathlib\n']
    for name in TopologicalSorter(deps).static_order():
        s=re.sub(r'^import [^\n]*\n','',src[name],flags=re.M)
        pieces += ['\nsection Check'+name+'\n',s,'\nend Check'+name+'\n']
    return ''.join(pieces)

def main():
    os.chdir(Path(__file__).resolve().parent)
    import audit
    if audit.generate()!=Path('Audit.lean').read_text():
        sys.exit('Outdated project audit')
    parser=argparse.ArgumentParser()
    parser.add_argument('--log',type=Path,default=Path('logs/one_pass.txt'))
    args=parser.parse_args()
    lean=os.getenv('LEAN_BIN') or shutil.which('lean')
    if not lean:
        sys.exit('Put lean on PATH or set LEAN_BIN and LEAN_PACKAGES')
    env=dict(os.environ)
    env.setdefault('LEAN_PACKAGES','.lake/packages')
    env.setdefault('ELAN_TOOLCHAIN', Path('lean-toolchain').read_text().strip())
    if 'LEAN_PACKAGES' in env:
        paths=sorted(Path(env['LEAN_PACKAGES']).resolve().glob('*/.lake/build/lib/lean'))
        env['LEAN_PATH']=os.pathsep.join(map(str,paths))
    lean = str(Path(lean).absolute())
    args.log.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory() as tmp:
        f=Path(tmp)/'CheckAll.lean'
        f.write_text(merged())
        with args.log.open('w') as log:
            result=subprocess.run([lean,'-j2',f.name],env=env,cwd=tmp,stdout=log,stderr=subprocess.STDOUT)
    s=args.log.read_text()
    if result.returncode or 'error:' in s or 'sorryAx' in s or "uses 'sorry'" in s:
        sys.exit('Lean failed. See '+str(args.log))
    allow={'Classical.choice','Quot.sound','propext'}
    ds=audit.declarations()
    seen=set(re.findall(r"'([^']+)' does not depend on any axioms",s))
    for d,ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s):
        seen.add(d)
        if set(x.strip() for x in ax.split(',') if x.strip())-allow:
            sys.exit('Review axioms for '+d)
    if ds.keys()-seen:
        sys.exit('Missing proofs '+str(ds.keys()-seen))
    print('PASS',len(ds),'named proofs re-elaborated with Mathlib as the only import.')
if __name__=='__main__':
    main()
