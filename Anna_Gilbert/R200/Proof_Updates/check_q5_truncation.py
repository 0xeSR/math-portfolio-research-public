"""Independent finite regression, not proof of the FPT theorem.
Uses all-vertex bags and binary edge-set joins to exercise exact patterns,
strict safe truncation, and support/profile merging against brute force."""
import itertools, random, collections
R=random.Random(20261228)

def check(n,edges,w):
    m=len(edges); full=(1<<m)-1
    masks=list(range(1<<m)); total=[sum(w[j] for j in range(m) if b>>j&1) for b in masks]
    mx=[max((w[j] for j in range(m) if b>>j&1),default=0) for b in masks]
    def shape(b):
        adj=[[] for _ in range(n)]
        for j,(u,v) in enumerate(edges):
            if b>>j&1: adj[u].append(v);adj[v].append(u)
        deg=tuple(map(len,adj))
        if max(deg)>2:return None
        seen=set(); pairs=[]; cyc=0
        for u in range(n):
            if deg[u]==0 or u in seen:continue
            q=[u]; seen.add(u); comp=[]
            while q:
                a=q.pop();comp.append(a)
                for v in adj[a]:
                    if v not in seen:seen.add(v);q.append(v)
            ends=tuple(sorted(a for a in comp if deg[a]==1))
            if len(ends)==0:cyc+=1
            elif len(ends)==2:pairs.append(ends)
            else:return None
        if cyc: return 'C' if cyc==1 and not pairs else None
        return (deg,tuple(sorted(pairs)))
    pat=[shape(b) for b in masks]
    empty=pat[0]
    cycles=[b for b in masks if pat[b]=='C']
    deficits={2*mx[b]-total[b] for b in cycles}
    k=len(deficits)
    broken=[(b,next(j for j in range(m) if b>>j&1 and w[j]==mx[b])) for b in cycles if 2*mx[b]>total[b]]
    def subsets(b):
        s=b
        while True:
            yield s
            if not s:return
            s=(s-1)&b
    def reps(b):
        out={}
        for f in subsets(b):
            p=pat[f]
            if p is not None and p!='C':out.setdefault(p,f)
        return out
    counts=[0,0]; max_profiles=0
    def dp(b,mode):
        nonlocal max_profiles
        J=reps(b); comp=full^b
        U={};L={}
        for p,f in J.items():
            if not f:continue
            vals={mx[q] for q in subsets(comp) if pat[f|q]=='C'}
            if vals:U[p]=max(vals);L[p]=min(vals)
        if not b:return [({(empty,0):0},0)],J
        if b&(b-1)==0:
            j=b.bit_length()-1; p=pat[b]
            out=[]
            for chosen in (0,1):
                prof={(empty,0):0}
                if p in U:
                    if chosen==0 and w[j]<U[p]:prof[(p,0)]=w[j]
                    if (chosen==0 or mode==1) and -w[j]<-L[p]:prof[(p,1)]=-w[j]
                out.append((prof,chosen))
            return merge(out),J
        # randomized balanced join
        ids=[j for j in range(m)if b>>j&1]; R.shuffle(ids)
        left=sum(1<<j for j in ids[:len(ids)//2]);right=b^left
        A,JA=dp(left,mode);B,JB=dp(right,mode)
        out=[]
        # test compatibility independence for every pair of witnesses
        for fa in subsets(left):
            pa=pat[fa]
            if pa not in JA:continue
            for fb in subsets(right):
                pb=pat[fb]
                if pb not in JB:continue
                assert pat[fa|fb]==pat[JA[pa]|JB[pb]]
        for (pa,ca),(pb,cb) in itertools.product(A,B):
            p={};bad=False
            for ((a,f),v),((b_,g),z) in itertools.product(pa.items(),pb.items()):
                if f+g>1:continue
                pnew=pat[JA[a]|JB[b_]]
                val=v+z
                if pnew=='C':
                    if f+g==1 and val<0:bad=True;break
                elif pnew is not None:
                    if pnew!=empty:
                        if pnew not in U:continue
                        if f+g==0 and val>=U[pnew]:continue
                        if f+g==1 and val>=-L[pnew]:continue
                    key=(pnew,f+g)
                    p[key]=min(p.get(key,val),val)
            if not bad:out.append((p,ca+cb))
        out=merge(out)
        max_profiles=max(max_profiles,len(out))
        for key in {(p,f) for prof,c in out for p,f in prof}:
            vals={prof[key] for prof,c in out if key in prof}
            assert len(vals)<=max(1,k),(n,edges,w,key,vals,deficits)
        return out,J
    def merge(rows):
        best={}
        for p,c in rows:
            key=tuple(sorted(p.items()))
            if key not in best or c<best[key][1]:best[key]=(p,c)
        return list(best.values())
    for mode in (0,1):
        optimum=min(b.bit_count() for b in masks if all(b & (c if mode==0 else c^(1<<h)) for c,h in broken))
        out,_=dp(full,mode)
        found=min(c for p,c in out)
        assert found==optimum,(n,edges,w,mode,found,optimum)
    return max_profiles,k

if __name__=='__main__':
    maxprof=0; maxk=0; broken_cases=0
    for i in range(500):
        n=R.randrange(3,7); E=list(itertools.combinations(range(n),2)); R.shuffle(E);E=E[:R.randrange(1,min(len(E),9)+1)]
        w=[R.randrange(1,16) for _ in E]
        mp,k=check(n,E,w); maxprof=max(maxprof,mp);maxk=max(maxk,k)
    print('PASS: 500 independently seeded positive integer graphs, 1000 exact support comparisons (both modes), compatibility checked for every partial-system pair at every join, and state alphabet sizes checked against actual signed deficits; max profiles',maxprof,'max κ_all',maxk)
