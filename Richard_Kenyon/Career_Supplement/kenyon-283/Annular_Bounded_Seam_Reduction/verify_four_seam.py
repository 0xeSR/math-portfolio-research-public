#!/usr/bin/env python3
"""Independent exact Laurent coefficient tests for K283 mixed seams."""
from collections import Counter
from itertools import combinations
from random import Random

def add(*terms):
    z = Counter()
    for t in terms:
        z.update(t)
    return +z if all(v>=0 for v in z.values()) else Counter({k:v for k,v in z.items() if v})

def plus(z, t, m=1):
    for k,v in t.items():
        z[k] += m*v
    return z

def mul(a,b):
    z=Counter()
    for x,v in a.items():
        for y,w in b.items():
            z[tuple(i+j for i,j in zip(x,y))] += v*w
    return z

def e(r,k,sgn=1):
    return Counter({tuple(sgn if i in s else 0 for i in range(r)):1
                    for s in map(set, combinations(range(r),k))})

def pad(r,values):
    return tuple(values)+(0,)*(r-len(values))

def signature(x):
    return tuple(sorted(x))

def compare(r, reps, basis, formulas):
    rng=Random(r)
    orbit=[signature(pad(r,v)) for v in reps]
    for _ in range(20):
        coeff=[rng.randrange(-40,41) for _ in reps]
        exp=Counter()
        for b,n in zip(basis,formulas(coeff,r)):
            plus(exp,b,n)
        assert set(signature(k) for k,v in exp.items() if v)<=set(orbit)
        for key,val in exp.items():
            if signature(key) in orbit: assert val==coeff[orbit.index(signature(key))],(r,key,val,coeff)
            else: assert val==0
        for v,c in zip(reps,coeff): assert exp[pad(r,v)]==c

for r in range(4,10):
    one=e(r,1); two=e(r,2); three=e(r,3); inv=e(r,1,-1); inv2=e(r,2,-1)
    one2=mul(one,one); invsq=mul(inv,inv)
    k=Counter({(0,)*r:1})
    basis22=[mul(one2,invsq), mul(one2,inv2), mul(two,invsq),mul(two,inv2),mul(one,inv),k]
    def f22(v,r):
        A,B,C,D,E,F=v
        # The half is always integer because r(r-3) even.
        return [A,B-2*A,C-2*A,D-2*B-2*C+4*A,E-B-C-(r-2)*D,
                F-r*(A-B-C+E)+r*(r-3)*D//2]
    compare(r,[(2,-2),(2,-1,-1),(1,1,-2),(1,1,-1,-1),(1,-1),()],basis22,f22)
    basis31=[mul(mul(one2,one),inv),mul(mul(one,two),inv),mul(three,inv),one2,two]
    def f31(v,r):
        A,B,C,D,E=v
        return [A,B-3*A,C-3*B+3*A,D-A-(r-1)*B,E-2*D+2*A+(r-2)*(2*B-C)]
    compare(r,[(3,-1),(2,1,-1),(1,1,1,-1),(2,),(1,1)],basis31,f31)
print("All exact Laurent coefficient tests passed: ranks 4–9; 20 random integer orbit assignments per rank per type, exhaustive monomial comparisons.")
