"""Replay the local import graph, using only fresh oleans and the specified mathlib."""
from pathlib import Path
import concurrent.futures as cf, re, os, subprocess, tempfile
root=Path(__file__).resolve().parent.parent
src=root/'source'
files={p.stem:p for p in src.glob('*.lean')}
deps={n:set(re.findall(r'^import\s+(\w+)',p.read_text(),re.M)) & files.keys() for n,p in files.items()}
jobs=int(os.environ.get('LEAN_REPLAY_JOBS','2'))
logs=root/'verification'/'clean-replay';logs.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(prefix='ismp-tail-') as build:
    env=dict(os.environ,LEAN_PATH=build+':'+os.environ['MATHLIB_LEAN_PATH'])
    def run(n):
        p=subprocess.run([env['LEAN'],'-j1','-o',f'{build}/{n}.olean',str(files[n].relative_to(root))],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        (logs/f'{n}.log').write_text(p.stdout)
        bad=p.returncode or re.search(r'\bsorryAx\b|declaration uses .sorry.|error[:(]',p.stdout)
        if bad: raise RuntimeError(f'{n}: checker failed or placeholder detected (see log)')
        print(f'{n} EXIT 0',flush=True)
    with cf.ThreadPoolExecutor(jobs) as pool:
        pending=set(files); done=set(); running={}
        while pending or running:
            for n in sorted(pending.copy()):
                if len(running)<jobs and deps[n]<=done:
                    running[pool.submit(run,n)]=n;pending.remove(n)
            if not running: raise RuntimeError('import cycle')
            ready,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
            for f in ready:
                f.result();done.add(running.pop(f))
print(f'PASS: {len(files)} local sources from a fresh olean directory',flush=True)
