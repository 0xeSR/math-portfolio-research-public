from pathlib import Path
import json
base=Path(__file__).parent
ds=json.loads((base/'trimer_frame_certificates.json').read_text())
def lit(v):
    if isinstance(v,list):return '['+', '.join(lit(i) for i in v)+']'
    if isinstance(v,tuple):return '('+', '.join(lit(i) for i in v)+')'
    if isinstance(v,bool):return str(v).lower()
    return str(v)
for d in ds:
    tag='Mixed' if not d['bent'] else 'Bent'
    b=lit(d['bent']);H,W,I,lo=(d[k] for k in ['H','W','I','lo'])
    with (base/f'TrimerFrame{tag}.lean').open('w') as f:
        f.write('import TrimerFrameBase\nopen TrimerFrame\nnamespace '+tag+'\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n')
        f.write(f'def rows : List (List Nat) := {lit(d["rows"])}\ndef states : List Nat := {lit(d["states"])}\n')
        f.write(f'theorem closed : automatonOK {I} {W} {b} rows states = true := by decide\n')
        for what,fn in [('side',f'sideOK {H} {I} {lo} {b}'),('corners',f'cornerOK {H} {W} {b}')]:
            ls=d[what];chunks=[]
            for index in range(0,len(ls),12):
                c=ls[index:index+12]
                name=f'{what}{index//12}'
                chunks.append(name)
                payload=lit([tuple([h,m,n,[tuple(t) for t in ts]]) for h,m,n,ts in c])
                f.write(f'def {name} : List Cert := {payload}\n')
                f.write(f'theorem {name}_valid : {name}.all ({fn}) = true := by decide\n')
            f.write(f'def {what} : List Cert := List.flatten [{", ".join(chunks)}]\n')
            if what=='side':keys=f'sideKeys {I} {lo} {H} rows'
            else:keys=f'cornerKeys {H} {W} {b}'
            f.write(f'theorem {what}_keys : {what}.map key = {keys} := by decide\n')
        f.write('#print axioms closed\n#print axioms side_keys\n#print axioms corners_keys\n#print axioms side0_valid\n#print axioms corners0_valid\nend '+tag+'\n')
