"""finite checks for all lines 'OK case n0 N ...' of a result file, n <= N+40 ; part i of k"""
import sys, time
from finite import table, check
rows=[l.split() for l in open(sys.argv[1]) if l.startswith("OK")][int(sys.argv[2])::int(sys.argv[3])]
for r in rows:
    f=r[1].split(","); case=(f[0],int(f[1]),int(f[2]),f[3]); N=int(r[3])+40; t=time.time(); T=table(case,N)
    bad=[n for n in range(1,N+1) if not check(case,T,n)]; print("finite",r[1],"n<=",N,"bad",bad,"%.0fs"%(time.time()-t),flush=True)
