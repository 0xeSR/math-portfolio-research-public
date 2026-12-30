import R04FiniteFlaggedFidelity
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R04AdaptiveFidelity
open Lean.Grind R04PauliOperator R04FiniteBessel R04DyadicChord R04FiniteRecovery R04FiniteFlaggedFidelity
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
local instance : NatCast F := Semiring.natCast
theorem dyadic_add (a b:Nat):dyadic (F:=F) (a+b)=dyadic a*dyadic b:=by
 unfold dyadic
 rw[Semiring.pow_add]
theorem dyadic_le_one (k:Nat):dyadic (F:=F) k≤1:=by
 have h:=dyadic_decreasing (F:=F) 0 k (Nat.zero_le _)
 rwa[dyadic_zero] at h
theorem adaptive_branch_upper (r s:Nat)(h:s≤r):
 dyadic (F:=F) (r-s)*(1+dyadic (2*s))/2≤(1+dyadic (2*r))/2:=by
 let p:=dyadic (F:=F) (r-s)
 let q:=dyadic (F:=F) (2*s)
 have hp:0≤p:=dyadic_nonnegative _
 have hq:0≤q:=dyadic_nonnegative _
 have hp1:p≤1:=dyadic_le_one _
 have hq1:q≤1:=dyadic_le_one _
 have hqp:q*p≤1:=by
   have hM:=OrderedRing.mul_le_mul_of_nonneg_right hq1 hp
   grind
 have hM:=OrderedRing.mul_nonneg (show 0≤1-p by grind) (show 0≤1-q*p by grind)
 have hEq:2*r=2*s+((r-s)+(r-s)):=by omega
 rw[hEq,dyadic_add,dyadic_add (r-s) (r-s)]
 change p*(1+q)/2≤(1+q*(p*p))/2
 grind
theorem adaptive_weighted_bound {A:Type}(L:List A)(r:Nat)(branchRank:A→Nat)(prob fid:A→F)
 (hRanks:∀a∈L,branchRank a≤r)(hWeight:∀a∈L,0≤prob a)
 (hNorm:sumOn L prob=1)
 (hBranch:∀a∈L,fid a≤dyadic (r-branchRank a)*(1+dyadic (2*branchRank a))/2):
 sumOn L (fun a=>prob a*fid a)≤(1+dyadic (2*r))/2:=by
 have h:=sum_le L (fun a=>prob a*fid a) (fun a=>prob a*((1+dyadic (2*r))/2)) (by
   intro a ha
   have h1:=hBranch a ha
   have h2:=adaptive_branch_upper (F:=F) r (branchRank a) (hRanks a ha)
   apply OrderedRing.mul_le_mul_of_nonneg_left _ (hWeight a ha)
   grind)
 rw[sumOn_mul_right,hNorm] at h
 grind
#print axioms dyadic_add
#print axioms dyadic_le_one
#print axioms adaptive_branch_upper
#print axioms adaptive_weighted_bound
end R04AdaptiveFidelity
