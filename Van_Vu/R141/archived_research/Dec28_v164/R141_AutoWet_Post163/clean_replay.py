import pathlib, subprocess, os, sys, concurrent.futures, hashlib, shutil, tempfile, re
here=pathlib.Path(__file__).resolve().parent
base=here.parent/'R141_Final_Source_Closure'
out=here/'CLEAN_REPLAY_RECEIPT.txt'
tool=pathlib.Path(os.environ.get('LEAN_BIN','/tmp/lean433_recovery/lean-4.33.0-linux/bin'))
order=(base/'ORDER.txt').read_text().split()+['R141ElementaryWetDivergence','R141WetSliceLower','R141WetDyadicBands','R141WetDivergence','R141AutomaticWetCLT','R141WetBoundaryNull','R141AutomaticWetCLTNoTrim']
with tempfile.TemporaryDirectory(prefix='R141_autowet_clean_',dir=here.parent) as wd:
    p=pathlib.Path(wd)
    for name in order:
        src=(here if (here/(name+'.lean')).is_file() else base)/(name+'.lean')
        shutil.copyfile(src,p/src.name)
    env=os.environ|{'LEAN_PATH':str(p),'PATH':str(tool)+':'+os.environ.get('PATH','')}
    dep={}
    for name in order:
        data=(p/(name+'.lean')).read_text()
        dep[name]=set(x for l in data.splitlines() if l.startswith('import ') for x in l.split()[1:] if x in order)
    def one(name):
        a=subprocess.run([str(tool/'lean'),'-t','0','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],cwd=p,env=env,capture_output=True,text=True)
        if a.returncode:return name,False,a.stdout+a.stderr
        b=subprocess.run([str(tool/'leanchecker'),name],cwd=p,env=env,capture_output=True,text=True)
        return name,b.returncode==0,a.stdout+a.stderr+b.stdout+b.stderr
    done=set(); pending=set(order); failed=False
    with out.open('w') as f, concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        f.write('Clean exact source closure (184 corrected base modules + 7 wet extensions). Strict warning-as-error, independent leanchecker; no named real implementation.\n')
        envv=subprocess.check_output([str(tool/'lean'),'--version'],text=True); f.write(envv); f.flush()
        while pending:
            ready=[n for n in order if n in pending and dep[n]<=done]
            if not ready: raise RuntimeError('Unresolved imports '+str(pending))
            for n,ok,log in pool.map(one,ready):
                f.write(('PASS' if ok else 'FAIL')+' strict+kernel '+n+'\n'+log+'\n'); f.flush()
                if not ok: failed=True
                else: done.add(n)
                pending.remove(n)
            print('Completed',len(done),'of',len(order),flush=True)
            if failed: sys.exit(1)
        f.write(f'ALL {len(done)} MODULES PASS\n')
    assert len(done)==191
