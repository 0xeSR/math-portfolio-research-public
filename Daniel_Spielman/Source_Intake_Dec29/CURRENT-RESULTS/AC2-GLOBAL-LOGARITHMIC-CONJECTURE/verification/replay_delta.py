#!/usr/bin/env python3
"""Clean local Lean replay of all .lean modules in one packet, all declared imports topologically sorted."""
import os,re,sys,subprocess,pathlib,shutil
root=pathlib.Path(sys.argv[1]).resolve()
out=pathlib.Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=True)
build=out/'build'; logs=out/'logs'
if build.exists():shutil.rmtree(build)
if logs.exists():shutil.rmtree(logs)
build.mkdir();logs.mkdir()
files={p.stem:p for p in root.rglob('*.lean') if not any(x in p.parts for x in ['fresh-build','qa','build'])}
if len(files)!=len(list(p for p in root.rglob('*.lean') if not any(x in p.parts for x in ['fresh-build','qa','build']))):raise SystemExit('duplicate module names')
deps={k:set() for k in files}
for k,p in files.items():
 for line in p.read_text().splitlines():
  if line.startswith('import '):
   for a in line.split()[1:]:
    if a in files:deps[k].add(a)
    elif not (a.startswith('Mathlib') or a.startswith('Lean') or a.startswith('Std') or a.startswith('Init')):
     raise SystemExit('External or missing local module: '+a+' from '+k)
env={**os.environ,'LEAN_PATH':str(build)+':'+os.environ['MATHLIB_LEAN_PATH']}
done=set(); failed=False
while len(done)<len(files):
 ready=[k for k in sorted(files) if k not in done and deps[k]<=done]
 if not ready:raise SystemExit('cycle or failed dependencies')
 for k in ready:
  s=files[k]; t=logs/(k+'.log')
  print(f'REPLAY {k}',flush=True)
  with t.open('wb') as f:
   result=subprocess.run([env['LEAN'],'-j1','-o',str(build/(k+'.olean')),s.name],cwd=s.parent,env=env,stdout=f,stderr=subprocess.STDOUT)
  txt=t.read_text()
  bad = result.returncode or 'sorryAx' in txt or re.search(r'\b(error:|error\(lean\.)',txt) or 'declaration uses `sorry`' in txt
  for ax in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",txt):
   if set(x.strip() for x in ax.split(','))-{'propext','Classical.choice','choice','Quot.sound',''}:bad=True
  if bad:
   print('FAILED',k,txt[-5000:],flush=True);sys.exit(1)
  done.add(k)
print('CLEAN REPLAY',len(done),'modules',flush=True)
