import HomogenizationBinomial
namespace HomogenizationLog
open Lean.Grind WalkAtoms HomogenizationBinomial
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
def C (n:Nat):K:=NatCast.natCast n
theorem C_add (n m:Nat):C (K:=K) (n+m)=C n+C m:=Semiring.natCast_add n m
theorem C_mul (n m:Nat):C (K:=K) (n*m)=C n*C m:=Semiring.natCast_mul n m
theorem C_zero : (C (K:=K) 0)=0:=Semiring.natCast_zero
theorem C_one : (C (K:=K) 1)=1:=Semiring.natCast_one
theorem C_nonneg (n:Nat):0≤C (K:=K) n:=OrderedRing.natCast_nonneg
theorem C_le (n m:Nat)(h:n≤m):C (K:=K) n≤C m:=by
 have he:n+(m-n)=m:=by omega
 have h1:=C_add (K:=K) n (m-n)
 rw[he] at h1
 have h2:=C_nonneg (K:=K) (m-n)
 grind
theorem C_pos (n:Nat)(h:0<n):0<C (K:=K) n:=by
 have h1:=C_le (K:=K) 1 n (by omega)
 rw[C_one] at h1
 grind
structure LogData (K:Type) [Mul K] [Sub K] [Add K] [LE K] [LT K] [OfNat K 0] where
 log : K→K
 mul : ∀ a b,0<a→0<b→log (a*b)=log a+log b
 mono : ∀ a b,0<a→a≤b→log a≤log b
 ratio : ∀ a b,0<b→b≤a→b*(log a-log b)≤a-b
def A (n q:Nat):K:=C (choose (2*n) (n+q))
theorem A_pos (n q:Nat)(hq:q≤n):0<A (K:=K) n q:=C_pos _ (choose_pos _ _ (by omega))
theorem A_ratio (n q:Nat)(hq:q≤n):
 (C (K:=K) n+C q+1)*A n (q+1)=(C n-C q)*A n q:=by
 have h:=congrArg (C (K:=K)) (offset_ratio n q hq)
 have ha:C (K:=K) (n+q+1)=C n+C q+1:=by rw[C_add,C_add,C_one]
 have hs:C (K:=K) (n-q)=C n-C q:=by
   have he:(n-q)+q=n:=by omega
   have h1:=C_add (K:=K) (n-q) q
   rw[he] at h1
   grind
 rw[C_mul,C_mul,ha,hs] at h
 unfold A
 have he:n+q+1=n+(q+1):=by omega
 rw[he] at h
 exact h
theorem log_step (L:LogData K)(n q:Nat)(hq:2*(q+1)≤n):
 C (K:=K) n*(L.log (A n q)-L.log (A n (q+1)))≤4*(C q+1):=by
 let x:K:=C n+C q+1
 let y:K:=C n-C q
 have hN:0<C (K:=K) n:=C_pos n (by omega)
 have hQ:0≤C (K:=K) q:=C_nonneg q
 have h2:2*C (K:=K) q+2≤C n:=by
   have h1:=C_le (K:=K) (2*(q+1)) n hq
   have h':C (K:=K) 2=2:=by
     have he:=C_add (K:=K) 1 1
     rw[C_one] at he
     grind
   rw[C_mul,C_add,C_one,h'] at h1
   grind
 have hy:0<y:=by unfold y;grind
 have hx:0<x:=by unfold x;grind
 have hxy:y≤x:=by unfold x y;grind
 have hp:0<A (K:=K) n q:=A_pos n q (by omega)
 have hp':0<A (K:=K) n (q+1):=A_pos n (q+1) (by omega)
 have hEq:x*A n (q+1)=y*A n q:=A_ratio n q (by omega)
 have hlog:=congrArg L.log hEq
 rw[L.mul _ _ hx hp',L.mul _ _ hy hp] at hlog
 have hD:L.log (A (K:=K) n q)-L.log (A n (q+1))=L.log x-L.log y:=by grind
 have hD0:0≤L.log x-L.log y:=by have hh:=L.mono y x hy hxy;grind
 have hB:C (K:=K) n≤2*y:=by unfold y;grind
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right hB hD0
 have h4:=L.ratio x y hy hxy
 have h5:=OrderedRing.mul_le_mul_of_nonneg_left h4 (show (0:K)≤2 by grind)
 rw[hD]
 have he:2*y*(L.log x-L.log y)=2*(y*(L.log x-L.log y)):=by grind
 rw[he] at h3
 unfold x y at h5
 grind
theorem log_loss (L:LogData K)(n q:Nat)(hq:2*q≤n):
 C (K:=K) n*(L.log (A n 0)-L.log (A n q))≤2*C q*(C q+1):=by
 induction q with
 | zero=>rw[C_zero];grind
 | succ q ih=>
   have hp:=ih (by omega)
   have hs:=log_step L n q (by omega)
   rw[C_add,C_one]
   grind
theorem finite_moderate_lower (L:LogData K)(n q:Nat)(hn:0<n)(hq:2*q≤n)(P:K)
 (hP:0<P)(hprob:P*C (2^(2*n))=A n q):
 0≤C n*(L.log P+L.log (C (2*n+1)))+2*C q*(C q+1):=by
 have hZ:0<C (K:=K) (2^(2*n)):=C_pos _ (Nat.pow_pos (by decide))
 have hT:0<C (K:=K) (2*n+1):=C_pos _ (by omega)
 have hA:0<A (K:=K) n 0:=A_pos n 0 (by omega)
 have hN:0≤C (K:=K) n:=C_nonneg n
 have hc:=central_count_bound (2*n)
 have he:(2*n)/2=n:=by omega
 rw[he] at hc
 have hC:=C_le (K:=K) _ _ hc
 rw[C_mul] at hC
 have hC':C (K:=K) (2^(2*n))≤C (2*n+1)*A n 0:=by unfold A;simpa using hC
 have hm:=L.mono (C (2^(2*n))) (C (2*n+1)*A n 0) hZ hC'
 rw[L.mul _ _ hT hA] at hm
 have hL:=congrArg L.log hprob
 rw[L.mul _ _ hP hZ] at hL
 have hD:L.log (A (K:=K) n 0)-L.log (A n q)≥ -(L.log P+L.log (C (2*n+1))):=by grind
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left hD hN
 have hLoss:=log_loss L n q hq
 grind
end HomogenizationLog
#print axioms HomogenizationLog.A_ratio
#print axioms HomogenizationLog.log_loss
#print axioms HomogenizationLog.finite_moderate_lower

