"""run certify_tr for the table cases_II.txt (ty m st J rho R mu n0 xi0 xi1 delta) ; part i of k"""
import sys
from certify_tr import certify_tr, q
g=lambda v: q(int(round(float(v)*1000)),1000)
rows=[l.split() for l in open(sys.argv[1]) if l.strip()][int(sys.argv[2])::int(sys.argv[3])]
for r in rows:
    try: certify_tr(r[0],int(r[1]),r[2],int(r[3]),g(r[4]),g(r[5]),g(r[6]),int(r[7]),(g(r[8]),g(r[9])),None if r[10]=="-" else g(r[10]),verbose=False)
    except Exception as e: print("FAILED",r,repr(e)[:300],flush=True)
