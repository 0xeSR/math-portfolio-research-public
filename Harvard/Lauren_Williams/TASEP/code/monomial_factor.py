"""Checks for the combinatorial proof of [KW, Theorem 1.3] (Problem 11.2). Standard library only.
Positions 0..n-1 are numbered in the reading direction of the type (right to left in the pictures of [KW]); bully paths move
in the direction of decreasing position (cyclically).
usage: python3 monomial_factor.py n     (n = 3..7: one-row steps ; n <= 5 also all multiline queues, n = 6 with argument 'all')"""
import itertools, sys
def alpha(lab,n,R,r):
    pos={l:p for p,l in lab.items()}; t=0; p=(pos[r+1]+1)%n
    while p!=pos[r]: t+=lab.get(p,R+1)>r+1; p=(p+1)%n
    return t
def step(up,S,n,R):
    """labels of row R from the labels of row R-1 ; T[s] = vacancies traversed by path s"""
    pos={l:p for p,l in up.items()}; cur={}; T={}
    for s in range(1,R):
        c=pos[s]; T[s]=set()
        while c not in S or c in cur:
            if c not in S: T[s].add(c)
            c=(c-1)%n
        cur[c]=s
    cur[[p for p in S if p not in cur][0]]=R
    return cur,T
def one_row(n):
    cnt=0
    for R in range(2,n):
        for P in itertools.permutations(range(1,n),R-2):
            up={0:1,**{p:k+2 for k,p in enumerate(P)}}
            for S in itertools.combinations(range(n),R):
                lo,T=step(up,set(S),n,R); b={l:p for p,l in lo.items()}; z=b[R]            # cut the ring at the ball labelled R
                a={l:(p-z)%n for p,l in up.items()}; bb={l:(p-z)%n for l,p in b.items()}
                assert all(bb[j]<=a[j] and a[j]>0 for j in a)                                     # no path crosses the cut
                vac=[q for q in range(n) if (q+z)%n not in lo]
                c=lambda k,y: sum(1 for j in range(1,k+1) if bb[j]<=y<a[j])                       # paths 1..k crossing from y+1 to y
                eps=lambda r: a[r]<a[r+1] and bb[r+1]<bb[r]
                for r in range(1,R-1):                                                            # identity (1)
                    assert alpha(lo,n,R,r)-alpha(up,n,R-1,r)==len(T[r+1])-len(T[r])+c(r,a[r+1])-c(r-1,a[r])-(n-r)*eps(r)
                assert alpha(lo,n,R,R-1)==n-R-len(T[R-1])-sum(q>a[R-1] for q in vac)               # identity (2)
                empty=sum((q+z)%n not in up for q in range(a[R-1]+1,n)); assert sum(q>a[R-1] for q in vac)==empty+c(R-2,a[R-1])   # (3)
                for i in range(1,R):                                                              # exact formula of the lemma
                    Aw=sum(alpha(lo,n,R,r) for r in range(i,R)); Au=sum(alpha(up,n,R-1,r) for r in range(i,R-1))
                    assert Au+n-R-len(T[i])-Aw==empty+c(i-1,a[i])+sum((n-r)*eps(r) for r in range(i,R-1))>=0
                # the explicit upper row for the word lo and the index i : equality
                for i in range(1,R):
                    k=R-1
                    while k>i and bb[k-1]>bb[k]: k-=1
                    up2={b[j]:j for j in range(1,k)}; free=[q for q in range(n-1,0,-1) if (q+z)%n not in up2]
                    for t in range(k,R): up2[(free[t-k]+z)%n]=t
                    lo2,T2=step(up2,set(S),n,R); assert lo2==lo and not any(T2[j] for j in range(1,k))
                    Aw=sum(alpha(lo,n,R,r) for r in range(i,R)); Au=sum(alpha(up2,n,R-1,r) for r in range(i,R-1)); assert Aw==Au+n-R-len(T2[i])
                cnt+=1
    print('n=%d: identities (1)-(3), the exact formula and the equality construction hold for all %d one-row steps'%(n,cnt),flush=True)
def all_queues(n):
    low={}; cnt=0
    for Q in itertools.product(*[itertools.combinations(range(n),r) for r in range(2,n)]):
        lab={0:1}; E=[0]*n; 
        for R in range(2,n):
            lab,T=step(lab,set(Q[R-2]),n,R); seen=set()
            for s in range(1,R):
                new=T[s]-seen; seen|=T[s]; E[s]+=n-R-len(new); E[R]+=len(new)                    # exponents of the weight of Def. 8.2
        w=tuple(lab.get(p,n) for p in range(n)); j=w.index(1); w=w[j:]+w[:j]; cnt+=1
        A=[0]+[sum(alpha({p:l for p,l in enumerate(w) if l<n},n,n-1,r) for r in range(i,n-1)) for i in range(1,n)] if w not in low else low[w][1]
        assert all(E[i]>=A[i] for i in range(1,n)); m=low[w][0] if w in low else [10**9]*n
        low[w]=([min(m[i],E[i]) for i in range(n)],A)
    assert all(m[1:]==A[1:] for m,A in low.values())
    print('n=%d: for all %d words the minimal exponents over all %d multiline queues are the predicted ones'%(n,len(low),cnt),flush=True)
n=int(sys.argv[1]); one_row(n)
if n<=5 or (n==6 and 'all' in sys.argv): all_queues(n)
