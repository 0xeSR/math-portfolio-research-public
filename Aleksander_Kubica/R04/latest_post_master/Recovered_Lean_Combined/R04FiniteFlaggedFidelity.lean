import R04AverageErasure
import R04DyadicChord
import R04FiniteRecovery
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R04FiniteFlaggedFidelity
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04ClassicalSecret R04Multiblock R04ErasureRank R04AverageErasure R04DyadicChord R04PauliOperator R04FiniteBessel R04ComplexBessel R04FiniteRecovery
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
local instance : NatCast F := Semiring.natCast
theorem dyadic_inverse_card (k:Nat):dyadic (F:=F) k=1/((2^k:Nat):F):=by
 induction k with
 |zero=>rw[dyadic_zero,Nat.pow_zero,Semiring.natCast_one];grind
 |succ k ih=>
   rw[dyadic_succ,ih,Nat.pow_succ,Semiring.natCast_mul]
   have hTwo:((2:Nat):F)=2:=by grind
   rw[hTwo]
   have hp:0<2^k:=Nat.pow_pos (by decide)
   have hpF:(0:F)<((2^k:Nat):F):=cast_pos _ hp
   grind
theorem sum_cast_nat {A:Type}(L:List A)(f:A→Nat):
 sumOn (F:=F) L (fun a=>(f a:F))=(((L.map f).sum:Nat):F):=by
 induction L with
 |nil=>simp only[sumOn,List.map_nil,List.sum_nil,Semiring.natCast_zero]
 |cons a L ih=>
   simp only[sumOn,List.map_cons,List.sum_cons,Semiring.natCast_add,ih]
theorem cast_mono (a b:Nat)(h:a≤b):(a:F)≤(b:F):=by
 have he:b=a+(b-a):=by omega
 rw[he,Semiring.natCast_add]
 have h0:(0:F)≤((b-a:Nat):F):=OrderedRing.natCast_nonneg
 grind
theorem average_dyadic_bound {A:Type}(L:List A)(r:Nat)(hr:0<r)(ell:A→Nat)
 (hMax:∀a∈L,ell a≤2*r)(hMean:L.length*r≤(L.map ell).sum):
 sumOn (F:=F) L (fun a=>dyadic (ell a))≤(L.length:F)*(1+dyadic (2*r))/2:=by
 let m:=2*r
 let S:=sumOn (F:=F) L (fun a=>dyadic (ell a))
 let T:=sumOn (F:=F) L (fun a=>(ell a:F))
 let q:=dyadic (F:=F) m
 have h:=sum_le L (fun a=>(ell a:F)*(1-q)) (fun a=>(m:F)*(1-dyadic (ell a)))
  (fun a ha=>dyadic_chord m (ell a) (hMax a ha))
 rw[sumOn_mul_right,sumOn_mul_left,sum_sub,sumOn_const] at h
 change T*(1-q)≤(m:F)*((L.length:F)*1-S) at h
 have hm:(m:F)=2*(r:F):=by
   unfold m
   rw[Semiring.natCast_mul]
   have hTwo:((2:Nat):F)=2:=by grind
   rw[hTwo]
 rw[hm] at h
 have hT:(L.length:F)*(r:F)≤T:=by
   unfold T
   rw[sum_cast_nat,←Semiring.natCast_mul]
   exact cast_mono _ _ hMean
 have hq:q≤1:=by
   have hh:=dyadic_decreasing (F:=F) 0 m (Nat.zero_le _)
   rwa[dyadic_zero] at hh
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_right hT (show 0≤1-q by grind)
 have hrF:(0:F)<(r:F):=cast_pos _ hr
 change S≤(L.length:F)*(1+q)/2
 by_cases hGoal:S≤(L.length:F)*(1+q)/2
 · exact hGoal
 · have hLt:(L.length:F)*(1+q)/2<S:=by grind
   have hLtMul:=OrderedRing.mul_lt_mul_of_pos_left hLt hrF
   grind
theorem all_flag_fidelity_bound {n:Nat}(G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)
 (bs:List (Block n))(hD:BlocksDisjoint bs)(hCover:blockUnion bs=fullMask)
 (hr:0<n-rank G)(fid:List (Mask n×Mask n)→F)
 (hBranch:∀rs∈allChoices bs,fid rs≤dyadic (erasedLogicalRank G (Eunion rs))):
 let L:=allChoices bs
 sumOn L fid/(L.length:F)≤(1+dyadic (2*(n-rank G)))/2:=by
 have hMean:=all_block_mean_logical_rank G hG hIso bs hD hCover
 have hBound:=average_dyadic_bound (F:=F) (allChoices bs) (n-rank G) hr
  (fun rs=>erasedLogicalRank G (Eunion rs))
  (fun rs _=>erasedLogicalRank_upper G _ hG hIso) hMean
 have hf:=sum_le _ _ _ hBranch
 have hLen:0<(allChoices bs).length:=by rw[choices_length];exact Nat.pow_pos (by decide)
 have hLenF:(0:F)<((allChoices bs).length:F):=cast_pos _ hLen
 have hInv:=inverse_nonneg ((allChoices bs).length:F) hLenF
 have hTot:sumOn (allChoices bs) fid≤((allChoices bs).length:F)*(1+dyadic (2*(n-rank G)))/2:=by grind
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right hTot hInv
 dsimp only
 rw[Field.div_eq_mul_inv]
 have he:(((allChoices bs).length:F)*(1+dyadic (2*(n-rank G)))/2)*((allChoices bs).length:F)⁻¹=
  (1+dyadic (2*(n-rank G)))/2:=by grind
 rwa[he] at hM
#print axioms dyadic_inverse_card
#print axioms sum_cast_nat
#print axioms cast_mono
#print axioms average_dyadic_bound
#print axioms all_flag_fidelity_bound
end R04FiniteFlaggedFidelity
