from fractions import Fraction as F
from pathlib import Path
from math import lcm
from itertools import permutations
import json
P=Path(__file__).parent
D=2**40; g=F(24,625)
rows=[list(map(int,s.split()[1:])) for s in (P/'n5_integer_intervals.log').read_text().splitlines() if s.startswith('CERT ')]
assert len(rows)==56 and rows[0][0]==0 and all(a[1]==b[0] for a,b in zip(rows,rows[1:]))
assert F(rows[-1][1],D)**2 >= g
root2=F(14142135623731,10**13); assert root2**2>2
records=[]
for nr,raw in enumerate(rows):
 xL,xR,H1,H2,B1,B2,bp,bn,Cu,c1,c2=map(lambda z:F(z,D),raw)
 d=xR*xR; c=[F(0),c1,c2,c2,c1,F(0)]; H=[F(0),H1,H2]; B=[F(0),B1,B2]
 assert 0<=xL<xR and xL*xL<g and d<1 and 0<bp<1 and 0<bn<1
 assert (1+bp)*(1-bp/4)**4 < 1-d
 assert (1-bn)*(1+bn/4)**4 < 1-d
 hb=sum((-1)**k*bp**k/F(k+2) for k in range(10))
 logub=sum(d**k/F(k+1) for k in range(8))+d**8/(9*(1-d))
 assert hb>0 and logub<=Cu**2*hb and Cu>0
 assert c1>0 and c2>0 and c1*c1>=Cu**2*F(4,5) and c2*c2>=Cu**2*F(6,5)
 assert 3-c2*xR>F(5,2)
 for l in (1,2):
  Q=H[l]*(l+c[l]*xR); ehi=2*Q
  assert H[l]>0 and 1-ehi>0 and (c[l]**2+c2**2)*xR*xR<(1-ehi)**2
  cm=1-bn; b=B[l]; dm=root2*c[l]*xR
  assert b>0 and cm>0
  if b<ehi:
   g1=lambda E: E-E**2/cm
   g2=lambda E: E-(E**2+dm**2)/(2*cm)
   if b<dm: assert min(g1(b),g1(min(dm,ehi)))>Q
   if ehi>dm: assert min(g2(max(b,dm)),g2(ehi))>Q
 lam=(2-g)*(g-xL*xL)/(1-xL*xL)
 def mbar(q,r):
  if q>r:return mbar(r,q)
  if q==r:
   z=c[q]*xR; e=max(-z,min(z,F(5,2)-q))
   return (q+e)*(5-q-e)/25
  a=q+c[q]*xR; b=5-r+c[5-r]*xR; t=5-(r-q)+c[r-q]*xR
  if a+b<=t:return a*b/25
  lo=t-b; mid=t/2
  return (mid**2 if lo<=mid<=a else max(lo*(t-lo),a*(t-a)))/25
 w=[H[min(j,5-j)]*(min(j,5-j)-c[min(j,5-j)]*xR)/5 for j in range(1,5)]
 assert all(z>0 for z in w)
 A=[[(w[q-1] if q==r else 0)-lam*mbar(q,r) for r in range(1,5)] for q in range(1,5)]
 den=lcm(*(z.denominator for row in A for z in row))
 M=[[int(z*den) for z in row] for row in A]
 assert all(F(M[i][j],den)==A[i][j] for i in range(4) for j in range(4))
 assert all(M[i][j]==M[j][i] for i in range(4) for j in range(4))
 def det(n):
  return sum((-1 if sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))%2 else 1)*__import__('math').prod(M[i][p[i]] for i in range(n)) for p in permutations(range(n)))
 minors=[det(n) for n in range(1,5)]
 assert min(minors)>0
 records.append({'raw':raw,'den':den,'matrix':M,'minors':minors})
(P/'n5_spectral_exact_data.json').write_text(json.dumps(records))
print(f"All {len(rows)} interval parameter bounds, 112 cut-cardinality and E-cap checks, and {len(rows)*4} positive exact Sylvester minors PASS.")
head='''import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace R77N5IntegerSpectral

-- Integer matrices are positive-denominator scalings of the exact rational
-- diagonal(path weights)-upperGap*Mbar matrices; their exact derivation from
-- dyadic conductance data is replayed independently by exact_n5_spectral.py.
def entry (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0
def det : (n:Nat) → (Nat→Nat→Int) → Int
  | 0, _ => 1
  | n+1, a => ((List.range (n+1)).map (fun j =>
      (if j % 2 = 0 then 1 else -1) * a 0 j *
      det n (fun i k => a (i+1) (if k < j then k else k+1)))).sum
def check (M : List (List Int)) : Bool :=
 ((List.range 4).all (fun i => (List.range 4).all (fun j => decide (entry M i j = entry M j i)))) &&
 ((List.range 4).all (fun k => decide (0 < det (k+1) (entry M))))

'''
forms=[head]
for i,r in enumerate(records):
 M=r['matrix']
 rows_lean='['+', '.join('['+', '.join(map(str,row))+']' for row in M)+']'
 forms.append(f"def matrix{i} : List (List Int) := {rows_lean}\n")
 forms.append(f"theorem matrix{i}_cert : check matrix{i} = true := by decide +kernel\n")
forms.append('\n'.join(f'#print axioms matrix{i}_cert' for i in range(len(records)))+'\nend R77N5IntegerSpectral\n')
(P/'R77N5IntegerSpectral.lean').write_text(''.join(forms))
