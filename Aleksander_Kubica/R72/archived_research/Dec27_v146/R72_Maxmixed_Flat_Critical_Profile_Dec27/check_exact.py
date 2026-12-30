from fractions import Fraction as F
from itertools import permutations
import sympy as s

def identity(l): return tuple(range(l))
def compose(a,b): return tuple(a[b[i]] for i in range(len(a)))
def inv(a):
    z=[0]*len(a)
    for i,j in enumerate(a): z[j]=i
    return tuple(z)
def length(a):
    seen=set(); count=0
    for i in range(len(a)):
      if i not in seen:
        count+=1
        while i not in seen: seen.add(i); i=a[i]
    return len(a)-count
def dis(a,b): return length(compose(inv(a),b))
def cycle(l, sets):
    a=list(range(l))
    for B in sets:
        for x,y in zip(B,B[1:]+B[:1]):a[x]=y
    return tuple(a)
def gram_inverse(P,d):
    C=s.Matrix([[s.Rational(d)**(-dis(a,b)) for b in P] for a in P])
    return C.inv()
def preserve(a,B):return set(a[i] for i in B)==set(B)
def diagram(l,K,M,stages,gR,gB,isolated=()):
    P=[a for a in permutations(range(l)) if all(preserve(a,B) for B in isolated)]
    Cinv=gram_inverse(P,K*M)
    K=s.Rational(K);M=s.Rational(M)
    # transfer row index sigma, col beta; gB can be outside P
    def step(v,st):
        out={b:s.S.Zero for b in P}
        for sig,x in v.items():
            if not x:continue
            if st=="haar":
                h=s.Matrix([[K**(-dis(sig,a))*M**(-length(a)) for a in P]])*Cinv
                for n,b in enumerate(P):out[b]+=x*h[n]*M**(-length(b))
            else:
                E=s.Rational(st)
                for b in P:out[b]+=x*E**(-length(b))*K**(-dis(sig,b))
        return out
    v={gB:s.S.One}
    for st in reversed(stages):v=step(v,st)
    return s.cancel(K**(length(gR)+length(gB))*sum(x*K**(-dis(b,gR)) for b,x in v.items()))

def test_restricted():
    # two p=2 blocks, isolate first or both. Test both boundary orientations.
    blocks=((0,1),(2,3));l=4
    full=cycle(l,(tuple(range(l)),));sep=cycle(l,blocks);small=cycle(2,((0,1),))
    count=0
    for K,M in [(2,3),(3,2)]:
      for stages in [("haar",),("haar","haar"),("haar",6),(6,"haar")]:
       m=diagram(2,K,M,stages,small,small)
       for left,right in [(full,sep),(sep,full)]:
        for A in [blocks[:1],blocks[1:],blocks]:
          x=diagram(4,K,M,stages,left,right,isolated=A)
          assert x==m*m,(K,M,stages,left,right,A,x,m*m)
          count+=1
    return count

def test_block_restoration():
    # Exhaust every short transposition walk from id on four points. Count
    # blocks mixed anywhere but preserved at endpoint <= 2*number of splits.
    l=4;B=((0,1),(2,3));trans=[]
    for i in range(l):
      for j in range(i+1,l):
       t=list(range(l));t[i],t[j]=t[j],t[i];trans.append(tuple(t))
    tested=0
    def visit(a,pathlen,mixed):
       nonlocal tested
       restored=sum(1 for j,b in enumerate(B) if j in mixed and preserve(a,b))
       assert restored<=pathlen-length(a)
       tested+=1
       if pathlen==6:return
       for t in trans:
          z=compose(a,t)
          visit(z,pathlen+1,mixed|{j for j,b in enumerate(B) if not preserve(z,b)})
    visit(identity(l),0,set())
    return tested

if __name__=='__main__':
 print("restricted inverse/twirl diagram multiplicativity exact cases:",test_restricted())
 print("last-restoration block inequality exhaustive transposition paths:",test_block_restoration())
