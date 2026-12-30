import R141UniformActualThreshold
namespace R141ActualRateComparison
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement R141GeneralWeightedStep R141ActualIntervalBase R141IntervalBase R141WeightedRecursive R141CutoffMoments R141ActualCapMetadataV2 R141ActualFamilyMoments R141ActualFlatBudgets R141ActualFixedCLT R141UniformFixedRates R141FixedRateConstants R141ActualFlatIntegrals R141FlattenScaleNet R141PoissonMarked R141QuantizedMarks R141AdmissibleCoupling R141Wasserstein R141RealExponential R141GaussianSteinSolution R141GaussianIntegral R141ScalarStein R141CylinderCountTransfer R141ContinuousFixedGrowth R141NestedSamples R141IntegratedPoissonCLT R141NormalizedMultiScaleIntegrals R141CapSupport R141PolarMain R141LocalVolumeVariance R141SignatureHullNormal R141StandardizedHullLimit R141ContinuousHullNormal R141UniformRateAlgebra R141FlatFixedGrowth R141ActualSignatureMesh R141BodyVolumeVariance R141ActualHullLocalization R141ActualHullNormal R141FiniteHullSeparation R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonCovariance R141MarkedEmptiness R141CapSignatureQuantization R141UniformCapVarianceV2 R141HullVarianceLimit R141SimplexEvent R141ScaleExponential SmartMatrixLimit SmartCompactSequence R141ActualIntegratedFixedCLT R141ActualModelFixedCLT R141UniformActualThreshold
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem power_index_mono_above_one (x:K)(hx:1≤x)(n m:Nat)(hnm:n≤m):power x n≤power x m:=by
 induction m with
 |zero=>
   have h:n=0:=by omega
   subst n
   exact Std.le_refl _
 |succ m ih=>
   by_cases h:n=m+1
   · subst n;exact Std.le_refl _
   · have h1:=ih (by omega)
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left hx (Std.le_of_lt (power_positive x (by grind) m))
     have he:power x (m+1)=x*power x m:=rfl
     rw[he]
     exact Std.le_trans h1 (by grind)
theorem root_degree_antitone (sup:SupExists (K:=K))(x:K)(hx:1≤x)(n m:Nat)(hn:0<n)(hnm:n≤m):
 posRoot sup m x≤posRoot sup n x:=by
 have hm:0<m:=by omega
 let y:=posRoot sup m x
 have hY:=root_spec sup m hm _ (by grind : 0<x)
 have h1:power (1:K) m=1:=R141PoissonAnalytic.power_one m
 have hR:=root_mono sup m hm (1:K) x (by grind) hx
 have he:posRoot sup m (1:K)=1:=root_eq sup m hm _ _ (by grind) h1
 rw[he] at hR
 have hP:=power_index_mono_above_one y hR n m hnm
 rw[hY.2] at hP
 have h:=root_mono sup n hn (power y n) x (power_positive _ hY.1 _) hP
 rw[root_eq sup n hn _ y hY.1 rfl] at h
 exact h
theorem reciprocal_root_order (sup:SupExists (K:=K))(V n:K)(hV:1≤V)(hVN:V≤n)(a b:Nat)(ha:0<a)(hab:a≤b):
 (posRoot sup a n)⁻¹≤(posRoot sup b V)⁻¹:=by
 have hb:0<b:=by omega
 have h1:=root_degree_antitone sup V hV a b ha hab
 have h2:=root_mono sup a ha V n (by grind) hVN
 exact inverse_order _ _ (root_spec sup b hb _ (by grind)).1 (Std.le_trans h1 h2)
theorem normalized_error_wet_rate (sup:SupExists (K:=K))(d:Nat)(hd:0<d)(n:Nat)(_hn:32≤n)(t V A B C:K)
 (ht:0<t)(hLT:(n:K)*t=1)(hV:1≤V)(hVN:V≤(n:K))(hC:0≤C)(hWet:t*V≤C*posRoot sup d t):
 normalizedErrorBound sup n t V A B≤(A*A+B*B*C+2*power (64:K) 4)*(posRoot sup (2*denom d+1) V)⁻¹:=by
 let q:=2*denom d+1
 have hQ:0<q:=by unfold q;omega
 have hD:=denom_lower d hd
 have hQ2:2≤q:=by unfold q;omega
 have hQd:d≤q:=by unfold q;omega
 have hnK:0<(n:K):=by grind
 have hT:t=(n:K)⁻¹:=by grind
 have h1:=reciprocal_root_order sup V (n:K) hV hVN 2 q (by omega) hQ2
 have h2:=reciprocal_root_order sup V (n:K) hV hVN d q hd hQd
 have h3:=reciprocal_root_order sup V (n:K) hV hVN 1 q (by omega) (by omega)
 have hRoot1:posRoot sup 1 (n:K)=(n:K):=root_eq sup 1 (by omega) _ _ hnK (by simp only[power];grind)
 rw[hRoot1,←hT] at h3
 have hn1:1≤(n:K):=by grind
 have ht1:t≤1:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hn1 (Std.le_of_lt ht)
   grind
 have hT2:t*t≤t:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right ht1 (Std.le_of_lt ht)
   grind
 have hW:=root_inverse sup d hd (n:K) hnK
 rw[←hT] at hW
 rw[hW] at hWet
 have hB:=OrderedRing.mul_le_mul_of_nonneg_left h2 hC
 have hWW:=Std.le_trans hWet hB
 have hA:=OrderedRing.mul_le_mul_of_nonneg_left h1 (sq_nonneg A)
 have hB2:=OrderedRing.mul_le_mul_of_nonneg_left hWW (sq_nonneg B)
 have hLast:=OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans hT2 h3) (OrderedRing.mul_nonneg (show 0≤(2:K) by grind) (Std.le_of_lt (power_positive (64:K) (by grind) 4)))
 unfold normalizedErrorBound
 change A*A*(posRoot sup 2 (n:K))⁻¹+B*B*t*V+2*power (64:K) 4*t*t≤(A*A+B*B*C+2*power (64:K) 4)*(posRoot sup q V)⁻¹
 unfold sq at *
 grind
noncomputable def familyTotalRateCoeff (sup:SupExists (K:=K))(d:Nat):K:=
 familyRateCoeff sup d+2*posRoot sup 2 (familyA sup d*familyA sup d+familyB sup d*familyB sup d*wetUpperConstant sup d+2*power (64:K) 4)*(familyAlpha sup d)⁻¹
theorem family_fixed_rate_same_power (sup:SupExists (K:=K))(d:Nat)(hd:0<d)(n:Nat)(hn:32≤n)(t V:K)
 (ht:0<t)(hLT:(n:K)*t=1)(hV:1≤V)(hVN:V≤(n:K))(hWet:t*V≤wetUpperConstant sup d*posRoot sup d t):
 familyRate sup d V+2*posRoot sup 2 (normalizedErrorBound sup n t V (familyA sup d) (familyB sup d))*(familyAlpha sup d)⁻¹≤
 familyTotalRateCoeff sup d*(posRoot sup (2*(2*denom d+1)) V)⁻¹:=by
 let q:=2*denom d+1
 have hq:0<q:=by unfold q;omega
 let A:=familyA sup d
 let B:=familyB sup d
 let C:=wetUpperConstant sup d
 let α:=familyAlpha sup d
 let T:=A*A+B*B*C+2*power (64:K) 4
 let r:=posRoot sup q V
 let z:=posRoot sup (2*q) V
 have hC:0<C:=wet_upper_constant_pos sup d hd
 have hα:0<α:=(capAlpha_pos_sq sup d (familyKappa d) hd (Field.IsOrdered.inv_pos_iff.mpr (cap_constants (K:=K) d).1)).1
 have hT:0<T:=by
   have h1:=sq_nonneg A
   have h2:=OrderedRing.mul_nonneg (sq_nonneg B) (Std.le_of_lt hC)
   have h3:=OrderedRing.mul_pos (by grind : 0<(2:K)) (power_positive (64:K) (by grind) 4)
   unfold T sq at *
   grind
 have hR:=root_spec sup q hq V (by grind)
 have hz:=root_spec sup (2*q) (by omega) V (by grind)
 have hZ:power z 2=r:=by
   symm
   apply (root_eq sup q hq V (power z 2) (power_positive _ hz.1 _))
   rw[power_iterate]
   exact hz.2
 have hRoot:posRoot sup 2 r=z:=root_eq sup 2 (by omega) _ _ hz.1 hZ
 have hE:=normalized_error_wet_rate sup d hd n hn t V A B C ht hLT hV hVN (Std.le_of_lt hC) hWet
 let E:=normalizedErrorBound sup n t V A B
 have hE0:0≤E:=normalized_error_nonneg sup n hn t V A B ht hV
 have hRInv:0<r⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hR.1
 have hER:=root_mono_nonneg sup 2 (by omega) E (T*r⁻¹) hE0 hE
 rw[root_mul sup 2 (by omega) T r⁻¹ hT hRInv,root_inverse sup 2 (by omega) r hR.1,hRoot] at hER
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right hER (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hα))
 have hM2:=OrderedRing.mul_le_mul_of_nonneg_left hM (show 0≤(2:K) by grind)
 rw[family_rate_factor]
 unfold familyTotalRateCoeff
 change familyRateCoeff sup d*z⁻¹+2*posRoot sup 2 E*α⁻¹≤(familyRateCoeff sup d+2*posRoot sup 2 T*α⁻¹)*z⁻¹
 grind
end R141ActualRateComparison
#print axioms R141ActualRateComparison.family_fixed_rate_same_power

