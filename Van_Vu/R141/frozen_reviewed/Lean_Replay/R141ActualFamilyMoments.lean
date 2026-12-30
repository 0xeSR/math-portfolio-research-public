import R141CutoffMoments
import R141ActualCapMetadataV2
namespace R141ActualFamilyMoments
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement R141GeneralWeightedStep R141ActualIntervalBase R141IntervalBase R141WeightedRecursive R141CutoffMoments R141ActualCapMetadataV2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def familyPartConstant (d:Nat):K:=
 power (2:K)⁻¹ d*((2:K)⁻¹*(power (2*(power (2:K)⁻¹ d)⁻¹) d)⁻¹)*(2:K)⁻¹
theorem family_part_constant_pos (d:Nat):0<familyPartConstant (K:=K) d:=by
 unfold familyPartConstant
 have hR:0<2*(power (2:K)⁻¹ d)⁻¹:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (power_positive _ (by grind) _))
 exact OrderedRing.mul_pos (OrderedRing.mul_pos (power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _) (OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr (by grind)) (Field.IsOrdered.inv_pos_iff.mpr (power_positive _ hR _)))) (Field.IsOrdered.inv_pos_iff.mpr (by grind))
theorem family_part_lower (d:Nat)(s V:K)
 (h:power (2:K)⁻¹ d*((s/2)/power (2*(power (2:K)⁻¹ d)⁻¹) d)≤2*V):
 familyPartConstant (K:=K) d*s≤V:=by
 have H:=OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤(2:K)⁻¹ by grind)
 unfold familyPartConstant
 grind
structure ActualMomentModel {A:Type}{d:Nat}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)
 (normal:A→V (K:=K) d)(off:A→K)(P:Volume (V (K:=K) d) K) where
 linear:LinearVolume M
 monotone:MonotoneVolume P
 boundary:BodyBoundaryAE P M (Body normal off)
 Q:Nat→Volume (V (K:=K) d) K
 cut:CutoffVolume P Q (fun x=>0<symmetricVolumeAt M (Body normal off) x)
 trees:∀k,WeightedModelTree sup A d M normal off (Q k)
 polar:∀x,Body normal off x→0<symmetricVolumeAt M (Body normal off) x→Nonempty (PolarBodyData M normal (shiftOffsets normal off x))
 count_valid:∀m (u:Fin m→V (K:=K) d)(b:Fin m→K),P.valid (countSet (K:=K) (fun i=>Capped (Body normal off) (u i) (b i)))
 p_count_valid:∀m (u:Fin m→V (K:=K) d)(b:Fin m→K),P.valid (fun x=>pPow sup d (countSet (K:=K) (fun i=>Capped (Body normal off) (u i) (b i)) x))
 interior_count_valid:∀m (u:Fin m→V (K:=K) d)(b:Fin m→K),P.valid (countSet (K:=K) (fun i x=>Capped (Body normal off) (u i) (b i) x∧0<symmetricVolumeAt M (Body normal off) x))
 p_interior_count_valid:∀m (u:Fin m→V (K:=K) d)(b:Fin m→K),P.valid (fun x=>pPow sup d (countSet (K:=K) (fun i y=>Capped (Body normal off) (u i) (b i) y∧0<symmetricVolumeAt M (Body normal off) y) x))
 cut_count_valid:∀k m (u:Fin m→V (K:=K) d)(b:Fin m→K),(Q k).valid (countSet (K:=K) (fun i x=>Capped (Body normal off) (u i) (b i) x∧0<symmetricVolumeAt M (Body normal off) x))
 cut_p_count_valid:∀k m (u:Fin m→V (K:=K) d)(b:Fin m→K),(Q k).valid (fun x=>pPow sup d (countSet (K:=K) (fun i y=>Capped (Body normal off) (u i) (b i) y∧0<symmetricVolumeAt M (Body normal off) y) x))
 cut_weight_valid:∀k s,0<s→(Q k).valid (actualWeight sup M (Body normal off) s)
noncomputable def familySecond (sup:SupExists (K:=K))(d:Nat):K:=secondMomentConstant sup d (familyPartConstant (K:=K) d) (bigMassConstant (K:=K) d)
noncomputable def familyHigher (sup:SupExists (K:=K))(d:Nat):K:=higherMomentConstant sup d (familyPartConstant (K:=K) d) (bigMassConstant (K:=K) d)
theorem family_moment_constants_nonneg (sup:SupExists (K:=K))(d:Nat)(hd:0<d):
 0≤familySecond sup d∧0≤familyHigher sup d:=by
 let l:=familyPartConstant (K:=K) d
 let h:=bigMassConstant (K:=K) d
 have hl:0<l:=family_part_constant_pos d
 have hh:0<h:=(cap_constants (K:=K) d).1
 have hR:=recursive_constant_nonneg sup d l h hl hh
 have hC:0<power (2:K) d*h:=OrderedRing.mul_pos (power_positive _ (by grind) _) hh
 have hI:0<(power (2:K) d*h)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hC
 have hR2:0<posRoot sup (denom d) ((power (2:K) d*h)⁻¹):=(root_spec sup _ (denom_pos _) _ hI).1
 have hP:0<polarMultiplicityConstant d l h:=polar_multiplicity_constant_pos _ _ _ hl hh
 have hC2:0<countRatioConstant sup d l h:=by unfold countRatioConstant;exact (root_spec sup d hd _ (OrderedRing.mul_pos hP hC)).1
 exact ⟨OrderedRing.mul_nonneg (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hR2)) hR,
  OrderedRing.mul_nonneg (Std.le_of_lt (root_spec sup _ (denom_pos _) _ hC2).1) hR⟩
set_option maxHeartbeats 3000000 in
theorem actual_family_moments (sup:SupExists (K:=K)){A:Type}{d:Nat}(M:AffineVolumeModel (d+1) K)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hBody:M.valid (Body normal off))
 (P:Volume (V (K:=K) (d+1)) K)(model:ActualMomentModel sup M normal off P)
 (s:K)(hs:0<s)(E:ActualScaleFamily M normal off s)
 (b:Fin E.m→K)(p:Fin E.m→V (K:=K) (d+1))
 (hBig:∀i,E.big i=Capped (Body normal off) (E.u i) (b i))
 (hP:∀i,Body normal off (p i)∧∀x,Body normal off x→dot (E.u i) (p i)≤dot (E.u i) x):
 P.I (fun x=>countSet (K:=K) E.big x*countSet E.big x)≤familySecond sup (d+1)*(E.m:K)*s∧
 P.I (fun x=>pPow sup (d+1) (countSet (K:=K) E.big x))≤familyHigher sup (d+1)*(E.m:K)*s:=by
 let part:=fun i x=>HalfShape normal off (centroid (E.cent i)) x∧Capped (Body normal off) (E.u i) (E.a i) x
 have hPart:∀i,M.valid (part i):=fun i=>affine_inter_valid M _ _ (M.trans_valid _ _ (M.dilate_valid _ _ (by grind) (shape_valid M normal off _ hBody))) (M.cap_valid _ hBody _ _)
 have hSub:∀i x,part i x→Capped (Body normal off) (E.u i) (b i) x:=by intro i x hx;rw[←hBig i];exact E.big_original i x hx.2
 have hLo:∀i,familyPartConstant (K:=K) (d+1)*s≤M.vol (part i):=fun i=>family_part_lower _ _ _ (E.half_mass i)
 have hHi:∀i,M.vol (Capped (Body normal off) (E.u i) (b i))≤bigMassConstant (K:=K) (d+1)*s:=by intro i;rw[←hBig i];exact E.big_mass i
 have H:=actual_separated_multiplicity_moments sup M model.linear normal off hBody P model.monotone model.boundary model.Q model.cut model.trees E.u p b part E.nonzero (fun i=>(hP i).1) (fun i=>(hP i).2) hPart hSub
    (fun i j x hij=>E.half_disjoint i j hij x) s (familyPartConstant (K:=K) (d+1)) (bigMassConstant (K:=K) (d+1)) hs (family_part_constant_pos _) (cap_constants (K:=K) _).1 hLo hHi model.polar
    (model.count_valid _ _ _) (model.p_count_valid _ _ _) (model.interior_count_valid _ _ _) (model.p_interior_count_valid _ _ _)
    (fun k=>model.cut_count_valid k _ _ _) (fun k=>model.cut_p_count_valid k _ _ _) (fun k=>model.cut_weight_valid k s hs)
 dsimp only at H
 have he:E.big=(fun i=>Capped (Body normal off) (E.u i) (b i)):=funext hBig
 rw[he]
 exact H
end R141ActualFamilyMoments
#print axioms R141ActualFamilyMoments.actual_family_moments

