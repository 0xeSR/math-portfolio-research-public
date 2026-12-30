import R141GaussianIntegral
import R141PositiveRootsDyadic
import R141MarkedEmptyEvents
namespace R141ScaleExponential
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonAnalytic R141PoissonSeries R141Determinant R141RealExponential R141GaussianIntegral R141PositiveRoots
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem exp_inverse_power_bound (sup:SupExists (K:=K))(x:K)(hx:0<x)(a:Nat)(ha:0<a):
 expReal sup (-x)≤power ((a:K)/x) a:=by
 let y:K:=x/(a:K)
 have haK:0<(a:K):=by cases a with |zero=>omega |succ a=>exact cast_succ_positive _
 have hy:0<y:=by unfold y;have h:=OrderedRing.mul_pos hx (Field.IsOrdered.inv_pos_iff.mpr haK);grind
 have hac:((a:K)*y)=x:=by unfold y;have h:=Field.mul_inv_cancel (show (a:K)≠0 by grind);grind
 have hEx:=exp_multiple (expReal sup) (exp_zero sup) (exp_add sup) y a
 rw[hac] at hEx
 have hL:=exp_ge_linear sup y (Std.le_of_lt hy)
 have hY:power y a≤power (expReal sup y) a:=power_monotone _ _ (Std.le_of_lt hy) (by grind) _
 have hPow:power y a≤expReal sup x:=by rw[←hEx];exact hY
 have hp:=power_positive y hy a
 have he:=exp_positive sup x
 have hInv: (expReal sup x)⁻¹≤(power y a)⁻¹:=by
   have hgoal:(expReal sup x)⁻¹≤1*(power y a)⁻¹:=by
     apply (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hp).2
     apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right he).1
     have hc:=Field.mul_inv_cancel (show expReal sup x≠0 by grind)
     have e:(expReal sup x)⁻¹*power y a*expReal sup x=power y a:=by grind
     rw[e]
     grind
   grind
 rw[exp_neg]
 have hEq:y⁻¹=(a:K)/x:=by
   have hc:=Field.mul_inv_cancel (show y≠0 by grind)
   have hc2:=Field.mul_inv_cancel (show x≠0 by grind)
   have hc3:=Field.mul_inv_cancel (show (a:K)≠0 by grind)
   unfold y at *
   grind
 rw[←power_inverse y (by grind) a,hEq] at hInv
 exact hInv
theorem exp_dyadic_decay (sup:SupExists (K:=K))(c:K)(hc:0<c)(a:Nat)(ha:0<a)(j:Nat):
 expReal sup (-(c*power (2:K) j))≤power ((a:K)/c) a*power ((2:K)⁻¹) (j*a):=by
 have h2:=power_positive (2:K) (by grind) j
 have hc2:=OrderedRing.mul_pos hc h2
 have h:=exp_inverse_power_bound sup _ hc2 a ha
 have he:(a:K)/(c*power (2:K) j)=((a:K)/c)*(power (2:K) j)⁻¹:=by
   have hc1:=Field.mul_inv_cancel (show c≠0 by grind)
   have hc2:=Field.mul_inv_cancel (show power (2:K) j≠0 by grind)
   have hc3:=Field.mul_inv_cancel (show c*power (2:K) j≠0 by grind)
   grind
 rw[he,power_product,←power_inverse (2:K) (by grind),power_iterate] at h
 exact h
end R141ScaleExponential
#print axioms R141ScaleExponential.exp_inverse_power_bound
#print axioms R141ScaleExponential.exp_dyadic_decay

namespace R141ScaleExponential
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonAnalytic R141PoissonSeries R141Determinant R141RealExponential R141GaussianIntegral R141PositiveRoots R141MarkedEmptiness R141PoissonMarked R141Admissible R141Packing R141L2 R141Polar R141HullContinuity R141QuantizedMarks R141CapSignatureQuantization
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem indicator_ub {S:Type}(E:S→Prop):UniformlyBounded (indicator (K:=K) E):=by
 refine ⟨1,by grind,?_⟩
 intro s
 classical
 by_cases h:E s
 · rw[ind_eq_one _ _ h];unfold bounded;grind
 · rw[ind_eq_zero _ _ h];unfold bounded;grind
theorem marked_test_union_empty_bound {X:Type}{m q:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(r:Fin m→X)
 (hp:sumV p=1)(hp0:∀i,0≤p i)(L:K)(hL:0≤L)(E:Fin q→X→Prop)
 (a:K)(ha:0≤a)(hRate:∀i,a≤hitMass p r (E i)*L):
 markedSingle sup p (fun z i=>stateInsert z (r i)) (fun _=>False) L (indicator (fun z=>∃i,NoHit (E i) z))≤
 (q:K)*expReal sup (-a):=by
 let P:=markedExpectation sup p (fun z i=>stateInsert z (r i)) (fun _=>False) hp hp0 L hL
 let f:Fin q→(X→Prop)→K:=fun i=>indicator (NoHit (E i))
 have hf:∀i,P.valid (f i):=fun i=>indicator_ub _
 have hU:P.valid (indicator (fun z=>∃i,NoHit (E i) z)):=indicator_ub _
 have hSum:=finite_sum_valid P.toDomain f hf
 have hpt:∀z,indicator (K:=K) (fun z=>∃i,NoHit (E i) z) z≤sumV (fun i=>f i z):=by
   intro z
   classical
   by_cases h:∃i,NoHit (E i) z
   · obtain ⟨i,hi⟩:=h
     rw[ind_eq_one _ _ ⟨i,hi⟩]
     have hi1:f i z=1:=ind_eq_one _ _ hi
     have hterm:=R141CapSupport.sum_ge_term (fun i=>f i z) (fun j=>ind_pos _ _) i
     rw[hi1] at hterm
     exact hterm
   · rw[ind_eq_zero (fun z=>∃i,NoHit (E i) z) z h]
     have hh:=R141Packing.sum_le (fun _:Fin q=>(0:K)) (fun j=>f j z) (fun j=>ind_pos _ _)
     rw[sum_zero] at hh
     exact hh
 have hM:=P.monotone _ _ hU hSum hpt
 rw[expectation_finite_sum P f hf] at hM
 have hR:∀i,P.E (f i)≤expReal sup (-a):=by
   intro i
   change markedSingle sup p (fun z i=>stateInsert z (r i)) (fun _=>False) L (indicator (NoHit (E i)))≤_
   rw[nohit_poisson sup p r (E i) hp hp0 L hL]
   have h0:0≤hitMass p r (E i)*L:=by have h:=hRate i;grind
   rw[←exp_nonneg_argument sup _ h0,←exp_neg]
   apply exp_monotone
   have h:=hRate i
   grind
 have hBound:=R141Packing.sum_le (fun i=>P.E (f i)) (fun _=>expReal sup (-a)) hR
 rw[sum_const] at hBound
 exact Std.le_trans hM hBound
end R141ScaleExponential
#print axioms R141ScaleExponential.marked_test_union_empty_bound

