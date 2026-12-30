"""Exact rational small-cone checks of marked support/profile identities.
Not a proof of asymptotic bound; catches local tag factorization mistakes."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product

def gate_options(s,t,u,beta):
    marked=bool(t)
    heat=[(0,F(1))] if s==0 else [(1,F(1,5)),(2,F(1,5)),(3,F(3,5))]
    out=[]
    for q,prob in heat:
        tq=q if marked else 0
        for births in range(4):
            if births&q: continue
            # Each empty output either stays identity or births with beta.
            noise=u**q.bit_count()*beta**births.bit_count()
            out.append((q|births,tq,prob,noise))
    return out

def exact_gate_identity():
    n=0
    for gamma in [F(1,8),F(1,3),F(3,4)]:
      u=1-(4*gamma-gamma*gamma)/3;beta=gamma*gamma;g=1+beta
      for s in range(4):
       for t in range(1,4):
        if t&~s: continue
        for q in (1,2,3):
         heatp={1:F(1,5),2:F(1,5),3:F(3,5)}[q]
         for J in range(4):
          if J&q:continue
          # conditional tag q; selected bg J disjoint from it.
          val=sum(prob*noise for S,T,prob,noise in gate_options(s,t,u,beta)
                  if T==q and (S&~T)&~J==0)/heatp
          assert val==u**q.bit_count()*g**J.bit_count(),(gamma,s,t,q,J,val)
          n+=1
    return n

def update(states,i,u,beta,tagged):
    out=defaultdict(F)
    mask=3<<i
    for key,w in states.items():
      if tagged: s,t=key
      else:s=key;t=0
      ls=(s>>i)&3; lt=(t>>i)&3
      for q,tq,prob,noise in gate_options(ls,lt,u,beta):
        S=(s&~mask)|(q<<i)
        T=(t&~mask)|(tq<<i)
        out[(S,T) if tagged else S]+=w*prob*noise
    return out

def cone_test(ell,m,gamma):
    u=1-(4*gamma-gamma*gamma)/3;beta=gamma*gamma
    n=2*ell+4*m
    # final full interval [0,n), first row [ell-1,n-(ell-1))
    first=ell-1; a=first+2*m; maskA=3<<a
    ordinary={s:F(3**s.bit_count()) for s in range(1<<n) if s&maskA}
    tagged={(s,s&maskA):w for s,w in ordinary.items()}
    for k in range(ell):
      lo=first-k;hi=n-lo
      for i in range(lo,hi,2):
        ordinary=update(ordinary,i,u,beta,False)
        tagged=update(tagged,i,u,beta,True)
      agg=defaultdict(F)
      for (s,t),w in tagged.items():
        assert t and not t&~s
        agg[s]+=w
      assert dict(agg)==ordinary,(ell,m,gamma,k)
    return len(ordinary),len(tagged)

if __name__=='__main__':
 print('exact marked-gate conditional profile identities:',exact_gate_identity())
 for ell,m in [(1,1),(2,1),(2,2)]:
  for gamma in [F(1,8),F(1,3)]:
    print('exact cone tag aggregation',ell,m,gamma,cone_test(ell,m,gamma))
