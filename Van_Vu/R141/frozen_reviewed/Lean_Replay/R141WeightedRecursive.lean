import R141GeneralWeightedStep
namespace R141WeightedRecursive
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement R141GeneralWeightedStep R141ActualIntervalBase R141IntervalBase
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
structure SliceOrdinaryModel {A:Type}{d:Nat}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)
 (N:AffineVolumeModel (d+1) K)(normal:A→V (K:=K) (d+1))(off:A→K)(R:K→Volume (V (K:=K) d) K)(s W:K) where
 radius:K
 radius_nonneg:0≤radius
 box:∀z,Box radius (Section (Body normal off) z)
 indicator_valid:∀z B,M.valid B→(R z).valid (indicator (fun y=>B y∧0<symmetricVolumeAt M (Section (Body normal off) z) y))
 centered:∀z y,Section (Body normal off) z y→0<symmetricVolumeAt M (Section (Body normal off) z) y→Nonempty (CenteredSectionData M (Section (Body normal off) z) y)
 polar:∀x,Body normal off x→0<symmetricVolumeAt N (Body normal off) x→Nonempty (PolarBodyData N normal (shiftOffsets normal off x))
 centroid:∀z u a,0<M.vol (Capped (Section (Body normal off) z) u a)→Nonempty (VolumeCentroid M (Capped (Section (Body normal off) z) u a))
 point:∀z u a,0<M.vol (Section (Capped (Body normal off) u a) z)→∃y,Section (Body normal off) z y
 weight_valid:∀z,(R z).valid (fun y=>power (posRoot sup (denom (d+1)) (safeRatio s (fun y=>symmetricVolumeAt N (Body normal off) (joinV z y)) y)) 2)
 subweight_valid:∀z j,(R z).valid (fun y=>posRoot sup (denom d) (safeRatio (coarseScale (d+1) j*s*W⁻¹) (symmetricVolumeAt M (Section (Body normal off) z)) y))
structure OrdinaryStepData {A:Type}{d:Nat}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)
 (N:AffineVolumeModel (d+1) K)(normal:A→V (K:=K) (d+1))(off:A→K)
 (P:Volume (V (K:=K) (d+1)) K)where
 L:LinearVolume N
 horizontal:HorizontalVolume M N
 monotone:MonotoneVolume P
 Q:Volume K K
 vertical:VerticalVolume Q
 R:K→Volume (V (K:=K) d) K
 radius:K
 radius_pos:0<radius
 box:Box radius (Body normal off)
 flat:∀B,N.valid B→(∃z,∀x,B x→x 0=z)→N.vol B=0
 cube:PositiveCubeVolume M
 ae:HyperplaneAE P
 weight_valid:∀s,0<s→P.valid (actualWeight sup N (Body normal off) s)
 count_valid:∀m (u:Fin m→V (K:=K) (d+1))(b:Fin m→K),
   P.valid (countSet (K:=K) (fun l x=>Capped (Body normal off) (u l) (b l) x∧0<symmetricVolumeAt N (Body normal off) x))
 models:∀t W,0<t→0<W→SliceOrdinaryModel sup M N normal off R t W
 measures:∀t W,0<t→0<W→ActualClassMeasure sup M N normal off P Q R t W
structure OrdinaryBaseData {A:Type}(sup:SupExists (K:=K))(M:AffineVolumeModel 1 K)
 (normal:A→V (K:=K) 1)(off:A→K)(P:Volume (V (K:=K) 1) K) where
 P0:Volume K K
 Q0:Volume K K
 VP:VerticalVolume P0
 VQ:VerticalVolume Q0
 monotone:MonotoneVolume P0
 line:LineVolumeModel M P P0 Q0 (Body normal off)
 a:K
 b:K
 body_eq:Body normal off=(fun x=>Interval a b (x 0))
 weight_valid:∀s,0<s→P.valid (actualWeight sup M (Body normal off) s)
 coordinate_weight_valid:∀s,0<s→P0.valid (fun t=>actualWeight sup M (Body normal off) s (lineVec t))
 cap_valid:∀u c,P.valid (indicator (fun x=>Capped (Body normal off) u c x∧0<symmetricVolumeAt M (Body normal off) x))
 coordinate_cap_valid:∀u c,P0.valid (indicator (fun t=>Capped (Body normal off) u c (lineVec t)∧0<symmetricVolumeAt M (Body normal off) (lineVec t)))
 interval_weight:∀s,0<s→P0.valid (intervalWeight sup a b s)
 left_weight:∀s h,0<s→0<h→P0.valid (endWeight sup 1 a (h*s) s)
 right_weight:∀s h,0<s→0<h→P0.valid (endWeight sup (-1) b (h*s) s)
 left_bin:∀s h j,0<s→0<h→P0.valid (indicator (endBin 1 a (h*s) j))
 right_bin:∀s h j,0<s→0<h→P0.valid (indicator (endBin (-1) b (h*s) j))
noncomputable def recursiveConstant (sup:SupExists (K:=K)) : Nat→K→K→K
 |0,_,_=>1
 |1,lo,hi=>16*hi*lo⁻¹*hi*posRoot sup 4 hi⁻¹
 |d+2,lo,hi=>stepConstant sup (d+1) lo hi (recursiveConstant sup (d+1) (classPartMassConstant (K:=K) (d+1)) (bigMassConstant (K:=K) (d+1)))
theorem step_constant_nonneg (sup:SupExists (K:=K))(d:Nat)(lo hi C:K)(hlo:0<lo)(hhi:0<hi)(hC:0≤C):
 0≤stepConstant sup d lo hi C:=by
 unfold stepConstant classConstant
 let T:=scaleFactor d hi
 have hT:0<T:=(scale_factor_bounds d hi hhi).2.1
 have hTi:0<T⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hT
 have hL:0<lo*T⁻¹:=OrderedRing.mul_pos hlo hTi
 have hH:0<hi*T⁻¹:=OrderedRing.mul_pos hhi hTi
 have hX:0<groupRangeConstant (d+1) (hi*T⁻¹):=group_range_constant_pos _ _ hH
 have hY:0<liftConstant (K:=K) d:=(lift_constants_positive (K:=K) d).2.2
 have hc:0<classTestMassConstant (K:=K) d:=class_test_constant_pos d
 have hZ:0<classPolarBoundConstant d (lo*T⁻¹) (hi*T⁻¹):=by
   unfold classPolarBoundConstant
   exact OrderedRing.mul_pos (polar_multiplicity_constant_pos _ _ _ hL hH)
    (power_positive _ (OrderedRing.mul_pos (OrderedRing.mul_pos hY (Field.IsOrdered.inv_pos_iff.mpr hc)) (Field.IsOrdered.inv_pos_iff.mpr hc)) _)
 have hR:0<posRoot sup (denom (d+1)) (groupRangeConstant (d+1) (hi*T⁻¹)):=(root_spec sup _ (denom_pos _) _ hX).1
 have hS:0<power (posRoot sup (denom (d+1)) (liftConstant (K:=K) d)) 2:=power_positive _ (root_spec sup _ (denom_pos _) _ hY).1 _
 have hU:0<posRoot sup (d+1) (classPolarBoundConstant d (lo*T⁻¹) (hi*T⁻¹)):=(root_spec sup _ (by omega) _ hZ).1
 have hJ:0<power (97:K) d:=power_positive _ (by grind) _
 have hClass:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Std.le_of_lt hS) (Std.le_of_lt hJ)) (Std.le_of_lt hU)) hC
 exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (Std.le_of_lt hR)) hClass) (Std.le_of_lt hT)
theorem recursive_constant_nonneg (sup:SupExists (K:=K))(d:Nat)(lo hi:K)(hlo:0<lo)(hhi:0<hi):
 0≤recursiveConstant sup d lo hi:=by
 induction d generalizing lo hi with
 |zero=>change (0:K)≤1;grind
 |succ n ih=>
   cases n with
   |zero=>
     change 0≤16*hi*lo⁻¹*hi*posRoot sup 4 hi⁻¹
     exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (Std.le_of_lt hhi)) (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hlo))) (Std.le_of_lt hhi))
       (Std.le_of_lt (root_spec sup 4 (by omega) _ (Field.IsOrdered.inv_pos_iff.mpr hhi)).1)
   |succ k=>
     change 0≤stepConstant sup (k+1) lo hi (recursiveConstant sup (k+1) (classPartMassConstant (K:=K) (k+1)) (bigMassConstant (K:=K) (k+1)))
     exact step_constant_nonneg sup _ _ _ _ hlo hhi (ih _ _ (class_part_constant_pos _) (cap_constants (K:=K) _).1)
def WeightedModelTree (sup:SupExists (K:=K))(A:Type) :
 (d:Nat)→(M:AffineVolumeModel d K)→(normal:A→V (K:=K) d)→(off:A→K)→(P:Volume (V (K:=K) d) K)→Prop
 |0,_,_,_,_=>False
 |1,M,normal,off,P=>Nonempty (OrdinaryBaseData sup M normal off P)
 |d+2,N,normal,off,P=>
   ∃M:AffineVolumeModel (d+1) K,∃data:OrdinaryStepData sup M N normal off P,
     ∀z,WeightedModelTree sup A (d+1) M (fun a=>tailV (normal a)) (fun a=>off a+normal a 0*z) (data.R z)
set_option maxHeartbeats 6000000 in
theorem recursive_actual_weighted_bound (sup:SupExists (K:=K))(d:Nat):
 ∀{A:Type}(M:AffineVolumeModel d K)(normal:A→V (K:=K) d)(off:A→K)(P:Volume (V (K:=K) d) K),
 M.valid (Body normal off)→WeightedModelTree sup A d M normal off P→
 ∀s lo hi:K,0<s→0<lo→0<hi→
 GeneralSeparatedBound M P normal off (actualWeight sup M (Body normal off) s)
   (fun x=>0<symmetricVolumeAt M (Body normal off) x) s lo hi (recursiveConstant sup d lo hi):=by
 induction d with
 |zero=>
   intro A M normal off P hAv hTree
   change False at hTree
   exact False.elim hTree
 |succ n ih=>
   cases n with
   |zero=>
     intro A M normal off P hAv hTree s lo hi hs hlo hhi m u c part hPart hSub hDis hPvol hCvol
     change Nonempty (OrdinaryBaseData sup M normal off P) at hTree
     let D:=Classical.choice hTree
     have H:=actual_interval_separated_bound sup M P D.P0 D.Q0 D.VP D.VQ D.monotone normal off hAv D.line D.a D.b D.body_eq u c part hPart hSub hDis
       s lo hi hs hlo hhi hPvol hCvol (D.weight_valid s hs) (D.coordinate_weight_valid s hs) (fun i=>D.cap_valid (u i) (c i)) (fun i=>D.coordinate_cap_valid (u i) (c i))
       (D.interval_weight s hs) (D.left_weight s hi hs hhi) (D.right_weight s hi hs hhi) (fun j=>D.left_bin s hi j hs hhi) (fun j=>D.right_bin s hi j hs hhi)
     change energy P _ _≤16*hi*lo⁻¹*hi*posRoot sup 4 hi⁻¹*s*(m:K)
     grind
   |succ k=>
     intro A N normal off P hAv hTree s lo hi hs hlo hhi
     change ∃M:AffineVolumeModel (k+1) K,∃data:OrdinaryStepData sup M N normal off P,
       ∀z,WeightedModelTree sup A (k+1) M (fun a=>tailV (normal a)) (fun a=>off a+normal a 0*z) (data.R z) at hTree
     obtain ⟨M,data,child⟩:=hTree
     let d:=k+1
     let l:=classPartMassConstant (K:=K) d
     let h:=bigMassConstant (K:=K) d
     let C:=recursiveConstant sup d l h
     let t:=scaleFactor d hi*s
     have ht:0<t:=OrderedRing.mul_pos (scale_factor_bounds d hi hhi).2.1 hs
     have hl:0<l:=class_part_constant_pos d
     have hh:0<h:=(cap_constants (K:=K) d).1
     have hC:0≤C:=recursive_constant_nonneg sup d l h hl hh
     let D:GeneralStepData sup M N normal off P t C:=by
       refine {
       L:=data.L,horizontal:=data.horizontal,monotone:=data.monotone,Q:=data.Q,vertical:=data.vertical,R:=data.R,radius:=data.radius,radius_pos:=data.radius_pos,box:=data.box,flat:=data.flat,cube:=data.cube,ae:=data.ae,
       weight_valid:=data.weight_valid,count_valid:=data.count_valid,models:=?_,measures:=fun W hW=>data.measures t W ht hW}
       intro W hW
       let O:=data.models t W ht hW
       refine {radius:=O.radius,radius_nonneg:=O.radius_nonneg,box:=O.box,indicator_valid:=O.indicator_valid,centered:=O.centered,polar:=O.polar,centroid:=O.centroid,point:=O.point,weight_valid:=O.weight_valid,subweight_valid:=O.subweight_valid,induction:=?_}
       intro z j
       let a:=coarseScale (K:=K) (d+1) j*t*W⁻¹
       have ha:0<a:=OrderedRing.mul_pos (OrderedRing.mul_pos (coarse_positive _ _) ht) (Field.IsOrdered.inv_pos_iff.mpr hW)
       let nz:=fun b=>tailV (normal b)
       let bz:=fun b=>off b+normal b 0*z
       have he:Section (Body normal off) z=Body nz bz:=section_body_eq normal off z
       have hValid:M.valid (Body nz bz):=by rw[←he];exact data.horizontal.section_valid _ hAv z
       have H:=ih M nz bz (data.R z) hValid (child z) a l h ha hl hh
       unfold actualWeight at H
       rw[←he] at H
       exact H
     exact arbitrary_scale_separated_step sup M N normal off hAv P s lo hi C hs hlo hhi hC D
end R141WeightedRecursive
#print axioms R141WeightedRecursive.recursive_actual_weighted_bound

