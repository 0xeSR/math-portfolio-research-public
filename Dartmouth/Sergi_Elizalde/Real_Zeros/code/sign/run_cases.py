"""run certify for every line of a table (type m a stat rho R mu n0 L); part i of k"""
import sys
from certify import certify
rows=[l.split() for l in open(sys.argv[1]) if l.strip()][int(sys.argv[2])::int(sys.argv[3])]
for r in rows:
    case=(r[0],int(r[1]),int(r[2]),r[3]); kr=2 if (r[0],r[3])==("mono","ides") else 0 if r[3]=="ilpk" and r[0]!="mono" else 1
    n0=int(r[7])
    for t in range(12):
        try: certify(case,r[4],r[5],r[6],n0,int(r[8]),(kr,1)); break
        except AssertionError as e:
            print("  retry",case,n0,e,flush=True); n0+=max(5,n0//20)
    else: print("FAILED",case,flush=True)
