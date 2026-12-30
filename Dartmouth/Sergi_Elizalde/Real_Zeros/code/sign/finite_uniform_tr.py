"""finite checks for 2134..m and 12..(m-2)m(m-1), 12<=m<=n<=190 (ides, ilpk: both patterns have the same polynomials; ipk: both separately)"""
import sys, time
from finite import table, check
i,k=int(sys.argv[1]),int(sys.argv[2]); N=190; jobs=[]
for m in range(12,N+1):
    for ty,st in(("tr","ides"),("tr","ipk"),("tl","ipk"),("tr","ilpk")): jobs.append((ty,m,0,st))
t=time.time(); c=0; bad=[]
for case in jobs[i::k]:
    T=table(case,N)
    for n in range(case[1],N+1):
        c+=1
        if not check(case,T,n): bad.append((case,n))
print("part",i,"of",k,"cases",len(jobs[i::k]),"polynomials",c,"not certified",bad,"%.0fs"%(time.time()-t),flush=True)
