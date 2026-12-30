import BandFlux
namespace BandEnergy
open Lean.Grind BandSum BandFlux
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem square_nonneg (x:K):0≤x*x:=by
 by_cases h:0≤x
 · exact OrderedRing.mul_nonneg h h
 · have h1:0≤ -x:=by grind
   have h2:=OrderedRing.mul_nonneg h1 h1
   grind
theorem edge_identity (a b x y:K):
 (a-b)*(x*x*a-y*y*b)=(x*a-y*b)*(x*a-y*b)-a*b*(x-y)*(x-y):=by grind
def test (n:Nat)(d g chi:Nat→K):K:=sum (fun i=>d i*chi i*chi i*g i*g i) n
def crossTest (n:Nat)(c:Nat→Nat→K)(g chi:Nat→K):K:=dsum n (fun i j=>c i j*(g i-g j)*(chi i*chi i*g i))
def diffTest (n:Nat)(c:Nat→Nat→K)(g chi:Nat→K):K:=
 dsum n (fun i j=>c i j*(g i-g j)*(chi i*chi i*g i-chi j*chi j*g j))
theorem sym_test (n:Nat)(c:Nat→Nat→K)(g chi:Nat→K)(hs:∀i j,i<n→j<n→c i j=c j i):
 2*crossTest n c g chi=diffTest n c g chi:=by
 unfold crossTest diffTest
 have h1:dsum n (fun i j=>c i j*(g i-g j)*(chi i*chi i*g i-chi j*chi j*g j))=
  dsum n (fun i j=>c i j*(g i-g j)*(chi i*chi i*g i)-c i j*(g i-g j)*(chi j*chi j*g j)):=by
   apply dsum_congr;intro i j hi hj;grind
 rw[h1,dsum_sub]
 have h2:=dsum_swap n (fun i j=>c i j*(g i-g j)*(chi j*chi j*g j))
 have h3:dsum n (fun i j=>c j i*(g j-g i)*(chi i*chi i*g i))=
  dsum n (fun i j=> -(c i j*(g i-g j)*(chi i*chi i*g i))):=by
   apply dsum_congr;intro i j hi hj;rw[hs i j hi hj];grind
 rw[h3,dsum_neg] at h2
 rw[h2]
 grind
theorem tested_balance (n:Nat)(c:Nat→Nat→K)(d g f chi:Nat→K)(eta t:K)
 (hEq:∀i,i<n→eta*d i*g i+t*sum (fun j=>c i j*(g i-g j)) n=f i)
 (hZero:∀i,i<n→f i*chi i=0):
 eta*test n d g chi+t*crossTest n c g chi=0:=by
 have h1:sum (fun i=>(eta*d i*g i+t*sum (fun j=>c i j*(g i-g j)) n)*(chi i*chi i*g i)) n=0:=by
   rw[←sum_zero (K:=K) n]
   apply sum_congr
   intro i hi
   rw[hEq i hi]
   have h:=hZero i hi
   grind
 have h2:sum (fun i=>(eta*d i*g i+t*sum (fun j=>c i j*(g i-g j)) n)*(chi i*chi i*g i)) n=
  sum (fun i=>eta*(d i*chi i*chi i*g i*g i)+t*sum (fun j=>c i j*(g i-g j)*(chi i*chi i*g i)) n) n:=by
   apply sum_congr
   intro i hi
   rw[sum_mul_right]
   grind
 rw[h2,sum_add,sum_mul_left,sum_mul_left] at h1
 exact h1
theorem caccioppoli (n:Nat)(c:Nat→Nat→K)(d g f chi:Nat→K)(eta t:K)
 (hs:∀i j,i<n→j<n→c i j=c j i)(hc:∀i j,i<n→j<n→0≤c i j)(ht:0≤t)
 (hEq:∀i,i<n→eta*d i*g i+t*sum (fun j=>c i j*(g i-g j)) n=f i)
 (hZero:∀i,i<n→f i*chi i=0):
 2*eta*test n d g chi≤t*dsum n (fun i j=>c i j*g i*g i*(chi i-chi j)*(chi i-chi j)):=by
 have hb:=tested_balance n c d g f chi eta t hEq hZero
 have hsT:=sym_test n c g chi hs
 have hD:diffTest n c g chi=
  dsum n (fun i j=>c i j*(chi i*g i-chi j*g j)*(chi i*g i-chi j*g j))-
  dsum n (fun i j=>c i j*g i*g j*(chi i-chi j)*(chi i-chi j)):=by
   rw[←dsum_sub]
   unfold diffTest
   apply dsum_congr
   intro i j hi hj
   have h:=edge_identity (g i) (g j) (chi i) (chi j)
   grind
 have hp:0≤dsum n (fun i j=>c i j*(chi i*g i-chi j*g j)*(chi i*g i-chi j*g j)):=by
   apply dsum_nonneg
   intro i j hi hj
   have h1:=OrderedRing.mul_nonneg (hc i j hi hj) (square_nonneg (chi i*g i-chi j*g j))
   grind
 have hP:=OrderedRing.mul_nonneg ht hp
 rw[hD] at hsT
 have hsT':=congrArg (fun z:K=>t*z) hsT
 have hX:2*eta*test n d g chi≤t*dsum n (fun i j=>c i j*g i*g j*(chi i-chi j)*(chi i-chi j)):=by grind
 have hPair:dsum n (fun i j=>2*(c i j*g i*g j*(chi i-chi j)*(chi i-chi j)))≤
  dsum n (fun i j=>c i j*g i*g i*(chi i-chi j)*(chi i-chi j)+c i j*g j*g j*(chi i-chi j)*(chi i-chi j)):=by
   apply dsum_le
   intro i j hi hj
   have h1:=square_nonneg (g i-g j)
   have h2:0≤c i j*(chi i-chi j)*(chi i-chi j):=by
     have hh:=OrderedRing.mul_nonneg (hc i j hi hj) (square_nonneg (chi i-chi j))
     grind
   have hh:=OrderedRing.mul_nonneg h1 h2
   grind
 rw[dsum_mul,dsum_add] at hPair
 have hSwap:=dsum_swap n (fun i j=>c i j*g j*g j*(chi i-chi j)*(chi i-chi j))
 have hSame:dsum n (fun i j=>c j i*g i*g i*(chi j-chi i)*(chi j-chi i))=
  dsum n (fun i j=>c i j*g i*g i*(chi i-chi j)*(chi i-chi j)):=by
   apply dsum_congr;intro i j hi hj;rw[hs i j hi hj];grind
 rw[hSame] at hSwap
 rw[hSwap] at hPair
 have hB:dsum n (fun i j=>c i j*g i*g j*(chi i-chi j)*(chi i-chi j))≤
  dsum n (fun i j=>c i j*g i*g i*(chi i-chi j)*(chi i-chi j)):=by grind
 have hY:=OrderedRing.mul_le_mul_of_nonneg_left hB ht
 grind
def tailMass (n:Nat)(A:Nat→Bool)(d g:Nat→K):K:=sum (sel A (fun i=>d i*g i*g i)) n
theorem tail_nonneg (n:Nat)(A:Nat→Bool)(d g:Nat→K)(hd:∀i,i<n→0≤d i):0≤tailMass n A d g:=by
 apply nonnegative_sel_sum
 intro i hi
 have h:=OrderedRing.mul_nonneg (hd i hi) (square_nonneg (g i))
 grind
theorem cutoff_penalty (n:Nat)(A:Nat→Bool)(c:Nat→Nat→K)(d g chi:Nat→K)(k:K)
 (hc:∀i j,i<n→j<n→0≤c i j)(hr:∀i,i<n→sum (c i) n=d i)
 (hCut:∀i j,i<n→j<n→c i j≠0→(chi i-chi j)*(chi i-chi j)≤sel A (fun _=>k) i):
 dsum n (fun i j=>c i j*g i*g i*(chi i-chi j)*(chi i-chi j))≤k*tailMass n A d g:=by
 have h1:dsum n (fun i j=>c i j*g i*g i*(chi i-chi j)*(chi i-chi j))≤
  dsum n (fun i j=>c i j*g i*g i*sel A (fun _=>k) i):=by
   apply dsum_le
   intro i j hi hj
   by_cases he:c i j=0
   · rw[he];grind
   · have hP:0≤c i j*g i*g i:=by
       have hh:=OrderedRing.mul_nonneg (hc i j hi hj) (square_nonneg (g i))
       grind
     have h:=OrderedRing.mul_le_mul_of_nonneg_left (hCut i j hi hj he) hP
     grind
 have h2:dsum n (fun i j=>c i j*g i*g i*sel A (fun _=>k) i)=k*tailMass n A d g:=by
   unfold dsum tailMass
   rw[←sum_mul_left]
   apply sum_congr
   intro i hi
   have he:sum (fun j=>c i j*g i*g i*sel A (fun _=>k) i) n=
    sum (fun j=>c i j*(g i*g i*sel A (fun _=>k) i)) n:=by apply sum_congr;intro j hj;grind
   rw[he,sum_mul_right,hr i hi]
   unfold sel
   cases ha:A i <;> simp_all <;> grind
 rw[h2] at h1
 exact h1
theorem upper_tail_test (n:Nat)(B:Nat→Bool)(d g chi:Nat→K)(hd:∀i,i<n→0≤d i)
 (h1:∀i,i<n→B i=true→chi i=1):tailMass n B d g≤test n d g chi:=by
 unfold tailMass test
 apply sum_le
 intro i hi
 unfold sel
 by_cases hB:B i=true
 · rw[if_pos hB,h1 i hi hB];grind
 · rw[if_neg hB]
   have h2:=OrderedRing.mul_nonneg (hd i hi) (OrderedRing.mul_nonneg (square_nonneg (chi i)) (square_nonneg (g i)))
   grind
theorem tail_halving (n:Nat)(A B:Nat→Bool)(c:Nat→Nat→K)(d g f chi:Nat→K)(eta t k:K)
 (hs:∀i j,i<n→j<n→c i j=c j i)(hc:∀i j,i<n→j<n→0≤c i j)(ht:0≤t)(ht1:t≤1)
 (hEta:0<eta)(hk:0≤k)(hk1:k≤eta)(hd:∀i,i<n→0≤d i)(hr:∀i,i<n→sum (c i) n=d i)
 (hEq:∀i,i<n→eta*d i*g i+t*sum (fun j=>c i j*(g i-g j)) n=f i)
 (hZero:∀i,i<n→f i*chi i=0)
 (hCut:∀i j,i<n→j<n→c i j≠0→(chi i-chi j)*(chi i-chi j)≤sel A (fun _=>k) i)
 (hB:∀i,i<n→B i=true→chi i=1):
 2*tailMass n B d g≤tailMass n A d g:=by
 have h1:=caccioppoli n c d g f chi eta t hs hc ht hEq hZero
 have h2:=cutoff_penalty n A c d g chi k hc hr hCut
 have h3:=upper_tail_test n B d g chi hd hB
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left h2 ht
 have h5:=OrderedRing.mul_le_mul_of_nonneg_left h3 (show 0≤2*eta by grind)
 have h6:=tail_nonneg n A d g hd
 have h7:=OrderedRing.mul_le_mul_of_nonneg_right ht1 (OrderedRing.mul_nonneg hk h6)
 have h8:=OrderedRing.mul_le_mul_of_nonneg_right hk1 h6
 have h9:eta*(2*tailMass n B d g)≤eta*tailMass n A d g:=by grind
 by_cases he:2*tailMass n B d g≤tailMass n A d g
 · exact he
 · have hh:=OrderedRing.mul_pos hEta (show 0<2*tailMass n B d g-tailMass n A d g by grind)
   grind
end BandEnergy
#print axioms BandEnergy.tail_halving
#print axioms BandEnergy.edge_identity
#print axioms BandEnergy.sym_test
#print axioms BandEnergy.caccioppoli

