"""Rebuild Gilbert sources from scratch with the locally configured Lean 4.24.0."""
import argparse, concurrent.futures, hashlib, os, pathlib, re, subprocess, sys, tempfile, shutil
P=pathlib.Path
os.chdir(P(__file__).resolve().parent)
args=argparse.ArgumentParser()
args.add_argument('--jobs',type=int,default=2)
args.add_argument('--build-dir',type=P,default=None)
args=args.parse_args()
binary=os.getenv('LEAN_BIN') or shutil.which('lean')
if not binary: sys.exit('Run with elan on PATH or set LEAN_BIN explicitly.')
lean=P(binary).absolute()
packages=P(os.getenv('LEAN_PACKAGES','.lake/packages')).resolve()
paths=sorted(packages.glob('*/.lake/build/lib/lean'))
if not (packages/'mathlib/.lake/build/lib/lean/Mathlib.olean').is_file():
    sys.exit('Set LEAN_PACKAGES to the .lake/packages directory containing built Mathlib.')
version=subprocess.check_output([lean,'--version'],text=True).strip()
print(version,flush=True)
if 'version 4.24.0,' not in version: sys.exit('Expected Lean 4.24.0')
logs=P('logs')
logs.mkdir(exist_ok=True)
(logs/'version.txt').write_text(version+'\n')
tmp=tempfile.TemporaryDirectory() if args.build_dir is None else None
build=(args.build_dir or P(tmp.name)).resolve()
build.mkdir(exist_ok=True)
if list(build.glob('*.olean')): sys.exit('Choose an empty build directory.')
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[build]+paths)))
sources={p.stem:p for p in P('.').glob('*.lean')}
deps={k:set(re.findall(r'^import (\w+)',p.read_text(),re.M))&sources.keys() for k,p in sources.items()}
def compile_file(k):
    f=sources[k]
    run=subprocess.run([lean,'-j2','-o',build/(k+'.olean'),f],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (logs/(k+'.txt')).write_text(run.stdout)
    ok=run.returncode==0 and 'sorryAx' not in run.stdout and "uses 'sorry'" not in run.stdout
    print('PASS' if ok else 'FAIL',k,flush=True)
    return ok
waiting=set(sources)
finished=set()
running={}
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while waiting or running:
        for k in sorted(waiting,key=lambda k:(-sum(k in d for d in deps.values()),-sources[k].stat().st_size,k)):
            if len(running)>=args.jobs: break
            if deps[k]<=finished:
                running[pool.submit(compile_file,k)]=k
                waiting.remove(k)
        if not running: break
        for task in concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED).done:
            k=running.pop(task)
            if task.result(): finished.add(k)
if set(sources)!=finished: sys.exit('Failed or skipped: '+str(set(sources)-finished))
(logs/'sources.sha256').write_text(''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+str(f)+'\n' for f in sorted(sources.values())))
print('Built',len(finished),'modules')
subprocess.run([sys.executable,'audit.py'],check=True)
# Do not use the archived sample output in place of an actual execution.
sample = subprocess.run([lean, '-j2', '--run', 'examples/RunRepairs.lean'],
                        env=env, check=True, stdout=subprocess.PIPE)
result = subprocess.run([sys.executable, 'examples/check.py'], input=sample.stdout, check=True, stdout=subprocess.PIPE)
P('examples/repairs.txt').write_bytes(sample.stdout)
P('examples/results.txt').write_bytes(result.stdout)
print(result.stdout.decode(),end='')
