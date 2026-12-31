#!/usr/bin/env python3
"""Exact small-word tests of combinatorial and weight inequalities, κ=1.
The written asymptotic proof does not depend on these finite tests.
"""
from collections import Counter
from math import comb, factorial
from fractions import Fraction

for N in range(2,10):
    count=Counter(); weight=Counter(); total=0
    def visit(i,x,y,faces,wt):
        global total
        remaining=N-i
        if y>remaining: return
        if not remaining:
            if x or y:return
            total+=1
            F=len(faces); L=N-F; s=F-2
            assert F>=2
            widths=sorted((w for _,w,_ in faces),reverse=True)
            assert widths[0]<=L and sum(widths)==2*L
            t=2*L-widths[0]-widths[1]
            # break width ties by chronological position
            giants=sorted(sorted(faces,key=lambda a:(-a[1],a[0]))[:2])
            assert giants[0][0]<=s+t+1 and N-giants[1][0]+1<=s+t+1
            assert giants[0][2]<=t and giants[1][1]-giants[1][2]<=t
            count[s,t]+=1;weight[s,t]+=wt
            return
        if y:visit(i+1,x+1,y-1,faces,wt)
        for a in range(x+1):
            for b in range(remaining-y):
                w=a+b
                visit(i+1,x-a,y+b,faces+[(i+1,w,a)],wt*factorial(w+2))
    visit(0,0,0,[],1)
    W0=factorial(N)**2
    assert count[0,0]==1 and weight[0,0]==W0
    for (s,t),c in count.items():
        if not s:continue
        cd=comb(N,s)*(s+t+1)**2*(t+1)**3*comb(t+2*s-1,t)
        assert c<=cd
        assert Fraction(weight[s,t],W0)<=Fraction(c*2**s*factorial(N-s)**2,factorial(N)**2) # max fixed s
        if s+t<N:
            bound=Fraction(cd*2**s*factorial(N-s)**2,factorial(N)**2)*Fraction(t+2,N-s-t)**t
            assert Fraction(weight[s,t],W0)<=bound
        if t==0 and s<N-2:
            assert c==comb(N,s)
            assert weight[s,t]==c*2**s*factorial(N-s)**2
    print(f'N={N}: {total} words, {len(count)} distinct (s,t); all exact count and weight checks PASS')
