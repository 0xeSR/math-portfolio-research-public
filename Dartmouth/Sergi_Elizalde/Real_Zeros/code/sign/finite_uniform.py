"""finite checks for m>=12: n<=120 (ides), n<=85 (ipk, ilpk), every m<=n, every overlap bound nu; if n < 2m-nu then p_n does not depend on nu (only nu=2 is run).
Also the case without any pattern (m>n)."""
import sys, time
from finite import table, check
i,k=int(sys.argv[1]),int(sys.argv[2]); jobs=[]
for st,N in(("ides",120),("ipk",85),("ilpk",85)):
    jobs.append((("mono",N+1,0,st),1,N))
    for m in range(12,N+1):
        jobs.append((("mono",m,0,st),m,N))
        if st=="ilpk": jobs.append((("dec",m,0,st),m,N))
        for a in range(2,m//2+1):
            lo=m if a==2 else 2*m-a
            if lo<=N: jobs.append((("ch",m,a,st),lo,N))
t=time.time(); c=0; bad=[]
for case,lo,N in jobs[i::k]:
    T=table(case,N)
    for n in range(lo,N+1):
        c+=1
        if not check(case,T,n): bad.append((case,n))
print("part",i,"of",k,"jobs",len(jobs[i::k]),"polynomials",c,"not certified",bad,"%.0fs"%(time.time()-t),flush=True)
