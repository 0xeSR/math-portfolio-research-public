import R141CylinderCountTransfer
import R141IntegratedPoissonCLT
import R141FlatFixedGrowth
namespace R141FixedRateConstants
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141QuantizedMarks R141NestedSamples R141AdmissibleCoupling R141Standardize R141Wasserstein R141TransferMain R141LocalCountTransfer R141GrowthCountTransfer R141PositiveRoots R141ActualHullNormal R141UniformRateAlgebra R141StandardizedHullLimit R141CylinderCountTransfer R141IntegratedPoissonCLT R141RationalMoments R141RealExponential R141AffineFrame
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def budgetT (q:Nat)(c C:K):K:=C*(1+(q:K)*power (5/(c/4)) 5)
def budgetTop (q:Nat)(c H:K):K:=(H+1)*(q:K)*power (16/(c/4)) 4
def budgetFirst (q:Nat)(c C H:K):K:=budgetTop q c H+2*budgetT q c C*(C*H)
def budgetSecond (q:Nat)(c C H M2:K):K:=budgetTop q c H+2*budgetT q c C*(1+M2*H)
noncomputable def budgetP (sup:SupExists (K:=K))(d q:Nat)(c C H Mp:K):K:=
 pPow sup d 2*(pPow sup d (budgetTop q c H)+2*pPow sup d 2*pPow sup d (budgetT q c C)*(Mp*H))
noncomputable def budgetRow (sup:SupExists (K:=K))(d q:Nat)(c C H M2 Mp:K):K:=
 budgetTop q c H*budgetFirst q c C H+2*budgetT q c C*(C+Mp)*pRoot sup d H*budgetSecond q c C H M2
noncomputable def capLowerFactor (sup:SupExists (K:=K))(d:Nat):K:=
 let k:=power (2:K)⁻¹ d
 let r:=k/32
 let e:=r/(4*((d:K)+1))
 let f:=((2:K)*(power (2*k⁻¹) d*power (2*coeffBound d) d))⁻¹
 let c:=f*power (2*e) d
 let v:=f*power (e/2) d
 let qProb:=(SeriesValue sup 1 (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 (v*qProb)*(v*qProb)*c
noncomputable def capAlpha (sup:SupExists (K:=K))(d:Nat)(κ:K):K:=
 posRoot sup 2 (κ*capLowerFactor sup d)
noncomputable def poissonRate (sup:SupExists (K:=K))(d q:Nat)(c C H M2 Mp κ VN:K):K:=
 let α:=capAlpha sup d κ
 10*(5*budgetRow sup d q c C H M2 Mp*α⁻¹*α⁻¹+budgetP sup d q c C H Mp*pPow sup d α⁻¹)*(posRoot sup (2*(2*denom d+1)) VN)⁻¹
noncomputable def fixedErrorSq (sup:SupExists (K:=K))(n:Nat)(D B:K):K:=
 D*posRoot sup 2 (n:K)+B*(n:K)+2*power (4*(5:K)⁻¹) (n/2)
theorem capLowerFactor_positive (sup:SupExists (K:=K))(d:Nat)(hd:0<d):0<capLowerFactor sup d:=by
 unfold capLowerFactor
 let k:K:=power (2:K)⁻¹ d
 let r:K:=k/32
 let e:K:=r/(4*((d:K)+1))
 let f:K:=((2:K)*(power (2*k⁻¹) d*power (2*coeffBound d) d))⁻¹
 let c:=f*power (2*e) d
 let v:=f*power (e/2) d
 let qProb:=(SeriesValue sup 1 (fun _=>1))⁻¹*power (c/(1+c)) (d+d)
 have hk0:0<k:=R141PoissonAnalytic.power_positive _ (by grind) _
 have hr0:0<r:=by unfold r;have h:=OrderedRing.mul_pos hk0 (Field.IsOrdered.inv_pos_iff.mpr (show (0:K)<32 by grind));grind
 have hd0:0<(d:K):=by cases d with |zero=>omega |succ d=>exact cast_succ_positive _
 have he0':0<e:=by unfold e;have h:=OrderedRing.mul_pos hr0 (Field.IsOrdered.inv_pos_iff.mpr (show 0<4*((d:K)+1) by grind));grind
 have hf0:0<f:=by
   unfold f
   exact Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos (by grind) (OrderedRing.mul_pos
      (R141PoissonAnalytic.power_positive _ (OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr hk0)) _)
      (R141PoissonAnalytic.power_positive _ (OrderedRing.mul_pos (by grind) (coeff_positive d)) _)))
 have hc0:0<c:=OrderedRing.mul_pos hf0 (R141PoissonAnalytic.power_positive _ (OrderedRing.mul_pos (by grind) he0') _)
 have hv0:0<v:=OrderedRing.mul_pos hf0 (R141PoissonAnalytic.power_positive _ (by grind) _)
 have hZ:=partition_ge_one sup 1 (by grind)
 have hcf:0<c/(1+c):=by have h:=OrderedRing.mul_pos hc0 (Field.IsOrdered.inv_pos_iff.mpr (show 0<1+c by grind));grind
 have hQP:0<qProb:=OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr (by grind)) (R141PoissonAnalytic.power_positive _ hcf _)
 exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hv0 hQP) (OrderedRing.mul_pos hv0 hQP)) hc0
theorem capAlpha_pos_sq (sup:SupExists (K:=K))(d:Nat)(κ:K)(hd:0<d)(hκ:0<κ):
 0<capAlpha sup d κ∧capAlpha sup d κ*capAlpha sup d κ=κ*capLowerFactor sup d:=by
 exact positive_root_square_eq sup _ (OrderedRing.mul_pos hκ (capLowerFactor_positive sup d hd))
theorem root_lower_from_cap_count (sup:SupExists (K:=K))(d N:Nat)(κ VN t:K)(hd:0<d)(hκ:0<κ)(hVN:1≤VN)(ht:0<t)(hN:κ*VN≤(N:K)):
 let α:=capAlpha sup d κ
 0<α∧0<α*α*t*t*VN∧α*α*t*t*VN≤(N:K)*t*t*capLowerFactor sup d:=by
 obtain ⟨hα,hAsq⟩:=capAlpha_pos_sq sup d κ hd hκ
 let α:=capAlpha sup d κ
 have hv:0<capLowerFactor sup d:=capLowerFactor_positive sup d hd
 refine ⟨hα,OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hα hα) ht) ht) (by grind),?_⟩
 have h:=OrderedRing.mul_le_mul_of_nonneg_right hN (Std.le_of_lt (OrderedRing.mul_pos (OrderedRing.mul_pos ht ht) hv))
 change α*α*t*t*VN≤_
 rw[hAsq]
 grind
theorem fixedErrorSq_nonneg (sup:SupExists (K:=K))(n:Nat)(D B:K)(hD:0≤D)(hB:0≤B):0≤fixedErrorSq sup n D B:=by
 unfold fixedErrorSq
 have hM:= (root_two_square sup (n:K) (nat_nonnegative n)).1
 have h1:=OrderedRing.mul_nonneg hD hM
 have h2:=OrderedRing.mul_nonneg hB (nat_nonnegative (K:=K) n)
 have h3:=OrderedRing.mul_nonneg (show (0:K)≤2 by grind) (Std.le_of_lt (R141PoissonAnalytic.power_positive (4*(5:K)⁻¹) (by grind) (n/2)))
 grind
theorem fixed_transfer_explicit_error {X:Type}(sup:SupExists (K:=K))(P:Expectation X K)(Q:Expectation (Nat→X) K)
 (G:(n:Nat)→(Fin n→X)→K)(L:HullCylinderLaw P Q G)(n:Nat)(hG:∀j xs,0≤G j xs∧G j xs≤1)
 (D B α t VN C R:K)(hD:0≤D)(hB:0≤B)(hα:0<α)(ht:0<t)(hVN:1≤VN)
 (hGrowth:∀r k,n≤2*r→tupleAverage P (k+r) (growthSquare G r k)≤(k:K)*D+(k:K)*(k:K)*B)
 (hVarL:α*α*t*t*VN≤poissonTupleVar sup P G n)(hVarU:poissonTupleVar sup P G n≤C*t*t*VN)
 (hSmall:4*fixedErrorSq sup n D B≤α*α*t*t*VN)
 (Gauss:(K→K)→K)
 (hPoisson:∀h,LipschitzOne h→Bound R
   (PoissonExpectation sup (n:K) (fun j=>tupleAverage P j (fun xs=>h ((posRoot sup 2 (poissonTupleVar sup P G n))⁻¹*(G j xs-poissonTupleMean sup P G n))))-Gauss h)):
 let sf:=posRoot sup 2 (tupleVar P G n)
 let δ:=posRoot sup 2 (fixedErrorSq sup n D B)
 (α*α*t*t*VN≤4*tupleVar P G n∧tupleVar P G n≤4*C*t*t*VN)∧
 ∀h,LipschitzOne h→Bound (R+2*δ*(α*t*posRoot sup 2 VN)⁻¹) (tupleAverage P n (fun xs=>h (sf⁻¹*(G n xs-tupleMean P G n)))-Gauss h):=by
 dsimp
 let δ:=posRoot sup 2 (fixedErrorSq sup n D B)
 let sig:=posRoot sup 2 (poissonTupleVar sup P G n)
 let M:=posRoot sup 2 (n:K)
 let V0:=t*t*VN
 have hM0:0≤M:=(root_two_square sup (n:K) (nat_nonnegative n)).1
 have hM2:M*M=(n:K):=(root_two_square sup (n:K) (nat_nonnegative n)).2
 have hδ0:0≤δ:=(root_two_square sup _ (fixedErrorSq_nonneg sup n D B hD hB)).1
 have hδ2:δ*δ=fixedErrorSq sup n D B:=(root_two_square sup _ (fixedErrorSq_nonneg sup n D B hD hB)).2
 have hV0:0<V0:=OrderedRing.mul_pos (OrderedRing.mul_pos ht ht) (by grind)
 have hAlphaV:0<α*α*V0:=OrderedRing.mul_pos (OrderedRing.mul_pos hα hα) hV0
 have hVarL':α*α*V0≤poissonTupleVar sup P G n:=by unfold V0;grind
 have hVarU':poissonTupleVar sup P G n≤C*V0:=by unfold V0;grind
 have hVar:0<poissonTupleVar sup P G n:=Std.lt_of_lt_of_le hAlphaV hVarL'
 have hSig0:0<sig:=(positive_root_square_eq sup _ hVar).1
 have hSig2:sig*sig=poissonTupleVar sup P G n:=(positive_root_square_eq sup _ hVar).2
 have hsm:2*δ≤sig:=by
   apply nonneg_root_le _ _ (by grind) (Std.le_of_lt hSig0)
   have he:(2*δ)*(2*δ)=4*(δ*δ):=by grind
   rw[he,hδ2,hSig2]
   exact Std.le_trans hSmall hVarL
 have hδB:D*M+B*(n:K)+2*power (4*(5:K)⁻¹) (n/2)≤δ*δ:=by rw[hδ2];exact Std.le_refl _
 have H:=actual_cylinder_fixed_normal_transfer sup P Q G L n hG D B M δ V0 (α*α) C R hD hB hM0 (by rw[hM2];exact Std.le_refl _) hGrowth hδ0 hδB hVar hsm (sq_nonneg α) (Std.le_of_lt hV0) hVarL' hVarU' Gauss hPoisson
 let r:=posRoot sup 2 VN
 have hr:0<r:=(positive_root_square_eq sup VN (by grind)).1
 have hr2:r*r=VN:=(positive_root_square_eq sup VN (by grind)).2
 have hL:α*t*r≤sig:=by
   apply nonneg_root_le _ _ (Std.le_of_lt (OrderedRing.mul_pos (OrderedRing.mul_pos hα ht) hr)) (Std.le_of_lt hSig0)
   have he:(α*t*r)*(α*t*r)=α*α*t*t*(r*r):=by grind
   rw[he,hr2,hSig2]
   exact hVarL
 have hInv:=R141MarkedOccupancy.inverse_order (α*t*r) sig (OrderedRing.mul_pos (OrderedRing.mul_pos hα ht) hr) hL
 have hE:=OrderedRing.mul_le_mul_of_nonneg_left hInv (show 0≤2*δ by grind)
 refine ⟨⟨?_,?_⟩,?_⟩
 · have h:=H.1.1;unfold V0 at h;grind
 · have h:=H.1.2;unfold V0 at h;grind
 · intro h hLip
   have hErr:R+2*δ*sig⁻¹≤R+2*δ*(α*t*r)⁻¹:=by grind
   exact rate_bound_mono _ _ _ hErr (H.2 h hLip)
end R141FixedRateConstants
#print axioms R141FixedRateConstants.root_lower_from_cap_count

#print axioms R141FixedRateConstants.fixed_transfer_explicit_error

