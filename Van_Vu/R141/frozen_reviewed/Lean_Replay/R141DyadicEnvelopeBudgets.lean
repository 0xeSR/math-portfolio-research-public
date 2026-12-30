
import R141RationalMultiplicityMoments
import R141ScaleExponential
namespace R141DyadicEnvelopeBudgets
open Lean.Grind SmartRealCompactness R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141CapSupport R141RationalMoments R141PositiveRoots R141Admissible R141WeightedNorm R141L2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem finite_maximum_index {n:Nat}(f:Fin n→K)(hn:0<n):
 ∃i,∀j,f j≤f i:=by
 cases n with
 |zero=>omega
 |succ n=>
   induction n with
   |zero=>exact ⟨0,fun j=>by have he:j=0:=Fin.ext (by omega);rw[he];exact Std.le_refl _⟩
   |succ n ih=>
     obtain ⟨i,hi⟩:=ih (fun j=>f j.castSucc) (by omega)
     by_cases h:f i.castSucc≤f (Fin.last (n+1))
     · refine ⟨Fin.last (n+1),?_⟩
       intro j
       refine Fin.lastCases (Std.le_refl _) (fun j=>Std.le_trans (hi j) h) j
     · refine ⟨i.castSucc,?_⟩
       intro j
       refine Fin.lastCases (by grind) (fun j=>hi j) j
theorem dyadic_weight_sum (n:Nat):sumV (fun i:Fin n=>power (2:K)⁻¹ i.val)≤2:=by
 have h:=R141Dyadic.geom_bound ((2:K)⁻¹) (by grind) (by grind) n
 have he:(fun i:Fin n=>R141Dyadic.powN ((2:K)⁻¹) i.val)=(fun i:Fin n=>power ((2:K)⁻¹) i.val):=by funext i;rw[power_eq_powN]
 rw[he] at h
 have e:(1-(2:K)⁻¹)⁻¹=2:=by grind
 rw[e] at h
 exact h
theorem weighted_pointwise_p (sup:SupExists (K:=K))(d:Nat){n:Nat}(f:Fin n→K)(hf:∀i,0≤f i):
 pPow sup d (sumV (fun i=>power (2:K)⁻¹ i.val*f i))≤
  pPow sup d 2*sumV (fun i=>pPow sup d (f i)):=by
 by_cases hn:n=0
 · subst n;simp only[sumV,pPow_zero];grind
 have hn':0<n:=by omega
 obtain ⟨i,hi⟩:=finite_maximum_index f hn'
 have hL:=sum_le (fun j=>power (2:K)⁻¹ j.val*f j) (fun j=>f i*power (2:K)⁻¹ j.val)
   (fun j=>by have hh:=OrderedRing.mul_le_mul_of_nonneg_right (hi j) (Std.le_of_lt (R141PoissonAnalytic.power_positive ((2:K)⁻¹) (by grind) j.val));grind)
 rw[sumV_scale] at hL
 have hS:=OrderedRing.mul_le_mul_of_nonneg_left (dyadic_weight_sum (K:=K) n) (hf i)
 have h0:0≤sumV (fun j=>power (2:K)⁻¹ j.val*f j):=nonneg_sum _ (fun j=>OrderedRing.mul_nonneg (Std.le_of_lt (R141PoissonAnalytic.power_positive ((2:K)⁻¹) (by grind) j.val)) (hf j))
 have hP:=pPow_mono sup d _ (2*f i) h0 (by grind)
 rw[pPow_mul sup d 2 (f i) (by grind) (hf i)] at hP
 have hTerm:=sum_ge_term (fun j=>pPow sup d (f j)) (fun j=>pPow_nonneg sup d _ (hf j)) i
 have hFin:=OrderedRing.mul_le_mul_of_nonneg_left hTerm (pPow_nonneg sup d 2 (by grind))
 exact Std.le_trans hP hFin
end R141DyadicEnvelopeBudgets
#print axioms R141DyadicEnvelopeBudgets.weighted_pointwise_p

namespace R141DyadicEnvelopeBudgets
open Lean.Grind SmartRealCompactness R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141CapSupport R141RationalMoments R141PositiveRoots R141Admissible R141WeightedNorm R141L2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem pPow_small_le_square (sup:SupExists (K:=K))(d:Nat)(x:K)(hx:0≤x)(hx1:x≤1):pPow sup d x≤x*x:=by
 have h:=root_mono_nonneg sup (denom d) (denom_pos d) x 1 hx hx1
 have h1:posRoot sup (denom d) (1:K)=1:=by rw[root_eq sup _ (denom_pos d) 1 1 (by grind) (power_one _)]
 rw[h1] at h
 unfold pPow
 have hh:=OrderedRing.mul_le_mul_of_nonneg_left h (sq_nonneg x)
 unfold sq at hh
 grind
theorem integrated_p_envelope (sup:SupExists (K:=K)){X:Type}(P:Volume X K)(d n:Nat)
 (N:Fin n→X→K)(theta:Fin n→K)(hN:∀i x,0≤N i x)(hTheta:∀i,0≤theta i)
 (hpv:∀i,P.valid (fun x=>pPow sup d (N i x)))
 (hEv:P.valid (fun x=>pPow sup d (sumV (fun i=>theta i*N i x))))
 (T M V:K)(hT:0≤T)(hM:0≤M)(hV:0≤V)
 (hDecay:∀i,theta i≤T*power ((2:K)⁻¹) (4*i.val))
 (hMom:∀i,P.I (fun x=>pPow sup d (N i x))≤M*V*power (2:K) (2*i.val)):
 P.I (fun x=>pPow sup d (sumV (fun i=>theta i*N i x)))≤2*pPow sup d 2*pPow sup d T*M*V:=by
 let R:K:=(2:K)⁻¹
 let f:Fin n→X→K:=fun i x=>power (2:K) i.val*theta i*N i x
 let coeff:Fin n→K:=fun i=>power (2:K) i.val*theta i
 have hCoeff:∀i,0≤coeff i:=fun i=>OrderedRing.mul_nonneg (Std.le_of_lt (R141PoissonAnalytic.power_positive (2:K) (by grind) i.val)) (hTheta i)
 have hF:∀i x,0≤f i x:=fun i x=>OrderedRing.mul_nonneg (hCoeff i) (hN i x)
 have hR:0<R:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hR1:R≤1:=by unfold R;grind
 have hEq:∀x,sumV (fun i=>power R i.val*f i x)=sumV (fun i=>theta i*N i x):=by
   intro x;congr 1;funext i
   have h:=power_product (2:K) R i.val
   have h2:(2:K)*R=1:=by unfold R;grind
   rw[h2,power_one] at h
   unfold f
   grind
 have hInt:∀i,P.valid (fun x=>pPow sup d (f i x)):=by
   intro i
   have he:(fun x=>pPow sup d (f i x))=(fun x=>pPow sup d (coeff i)*pPow sup d (N i x)):=by
     funext x;exact pPow_mul sup d _ _ (hCoeff i) (hN i x)
   rw[he];exact P.scale _ _ (hpv i)
 have hSum:=finite_sum_valid P.toDomain (fun i x=>pPow sup d (f i x)) hInt
 have hPt:∀x,pPow sup d (sumV (fun i=>theta i*N i x))≤pPow sup d 2*sumV (fun i=>pPow sup d (f i x)):=by
   intro x;have h:=weighted_pointwise_p sup d (fun i=>f i x) (fun i=>hF i x)
   rw[hEq x] at h;exact h
 have hI:=P.monotone _ _ hEv (P.scale _ _ hSum) hPt
 rw[P.linear_scale _ _ hSum,finite_sum_integral P _ hInt] at hI
 have hC:∀i,coeff i≤T*power R (3*i.val):=by
   intro i
   have h:=OrderedRing.mul_le_mul_of_nonneg_left (hDecay i) (Std.le_of_lt (R141PoissonAnalytic.power_positive (2:K) (by grind) i.val))
   have he:4*i.val=i.val+3*i.val:=by omega
   rw[he,power_add] at h
   have hprod:=power_product (2:K) R i.val
   have e:(2:K)*R=1:=by unfold R;grind
   rw[e,power_one] at hprod
   have hh:power (2:K) i.val*(T*(power R i.val*power R (3*i.val)))=T*power R (3*i.val):=by
     calc
       _=(power (2:K) i.val*power R i.val)*(T*power R (3*i.val)):=by grind
       _=_:=by rw[←hprod];grind
   change coeff i≤_
   exact hh ▸ h
 have hJ:∀i,P.I (fun x=>pPow sup d (f i x))≤pPow sup d T*M*V*power R i.val:=by
   intro i
   have he:(fun x=>pPow sup d (f i x))=(fun x=>pPow sup d (coeff i)*pPow sup d (N i x)):=by
     funext x;exact pPow_mul sup d _ _ (hCoeff i) (hN i x)
   rw[he,P.linear_scale _ _ (hpv i)]
   have hP:=pPow_mono sup d _ _ (hCoeff i) (hC i)
   rw[pPow_mul sup d T _ hT (Std.le_of_lt (R141PoissonAnalytic.power_positive R hR _))] at hP
   have hRpow:power R (3*i.val)≤1:=by
     have h:=power_monotone R 1 (Std.le_of_lt hR) hR1 (3*i.val)
     rwa[power_one] at h
   have hRsmall:=pPow_small_le_square sup d _ (Std.le_of_lt (R141PoissonAnalytic.power_positive R hR _)) hRpow
   have hP2:=OrderedRing.mul_le_mul_of_nonneg_left hRsmall (pPow_nonneg sup d T hT)
   have hP3:=Std.le_trans hP hP2
   have hMom0:0≤P.I (fun x=>pPow sup d (N i x)):=by
     have h:=P.monotone (fun _=>0) _ (P.const _) (hpv i) (fun x=>pPow_nonneg sup d _ (hN i x))
     rw[I_zero] at h
     exact h
   have hA:=OrderedRing.mul_le_mul_of_nonneg_right hP3 hMom0
   have hP4:0≤pPow sup d T*(power R (3*i.val)*power R (3*i.val)):=OrderedRing.mul_nonneg (pPow_nonneg sup d T hT) (sq_nonneg _)
   have hB:=OrderedRing.mul_le_mul_of_nonneg_left (hMom i) hP4
   have hAB:=Std.le_trans hA hB
   have hpow:=power_product (2:K) R (2*i.val)
   have e:(2:K)*R=1:=by unfold R;grind
   rw[e,power_one] at hpow
   have he6:3*i.val+3*i.val=2*i.val+4*i.val:=by omega
   have hR6:power R (3*i.val)*power R (3*i.val)=power R (2*i.val)*power R (4*i.val):=by rw[←power_add,he6,power_add]
   rw[hR6] at hAB
   have hR4:power R (4*i.val)≤power R i.val:=power_index_antitone R hR hR1 _ _ (by omega)
   have hfinal:=OrderedRing.mul_le_mul_of_nonneg_left hR4 (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (pPow_nonneg sup d T hT) hM) hV)
   have hh:pPow sup d T*(power R (2*i.val)*power R (4*i.val))*(M*V*power (2:K) (2*i.val))=pPow sup d T*M*V*power R (4*i.val):=by
     calc
       _=(power (2:K) (2*i.val)*power R (2*i.val))*(pPow sup d T*M*V*power R (4*i.val)):=by grind
       _=_:=by rw[←hpow];grind
   rw[hh] at hAB
   exact Std.le_trans hAB hfinal
 have hB:=sum_le (fun i=>P.I (fun x=>pPow sup d (f i x))) (fun i=>pPow sup d T*M*V*power R i.val) hJ
 rw[sumV_scale] at hB
 have hB2:=OrderedRing.mul_le_mul_of_nonneg_left (dyadic_weight_sum (K:=K) n) (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (pPow_nonneg sup d T hT) hM) hV)
 have hB3:=OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans hB hB2) (pPow_nonneg sup d 2 (by grind))
 grind
end R141DyadicEnvelopeBudgets
#print axioms R141DyadicEnvelopeBudgets.integrated_p_envelope

namespace R141DyadicEnvelopeBudgets
open Lean.Grind SmartRealCompactness R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141PositiveRoots R141ScaleExponential R141RealExponential
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem cap_scale_coefficient (sup:SupExists (K:=K))(t c:K)(ht:0≤t)(hc:0<c)(j:Nat):
 t*power (2:K) j*expReal sup (-(c*power (2:K) j))≤
 (t*power (5/c) 5)*power ((2:K)⁻¹) (4*j):=by
 have hb:=exp_dyadic_decay sup c hc 5 (by omega) j
 have hcast:((5:Nat):K)=5:=by grind
 rw[hcast] at hb
 have h:=OrderedRing.mul_le_mul_of_nonneg_left hb (OrderedRing.mul_nonneg ht (Std.le_of_lt (R141PoissonAnalytic.power_positive (2:K) (by grind) j)))
 have hJ:j*5=j+4*j:=by omega
 rw[hJ,power_add] at h
 have hprod:=power_product (2:K) ((2:K)⁻¹) j
 have e:(2:K)*(2:K)⁻¹=1:=by grind
 rw[e,power_one] at hprod
 have hh:t*power (2:K) j*(power (5/c) 5*(power (2:K)⁻¹ j*power (2:K)⁻¹ (4*j)))=(t*power (5/c) 5)*power ((2:K)⁻¹) (4*j):=by
   calc
     _=(power (2:K) j*power (2:K)⁻¹ j)*((t*power (5/c) 5)*power ((2:K)⁻¹) (4*j)):=by grind
     _=_:=by rw[←hprod];grind
 rw[hh] at h
 exact h
end R141DyadicEnvelopeBudgets
#print axioms R141DyadicEnvelopeBudgets.cap_scale_coefficient

