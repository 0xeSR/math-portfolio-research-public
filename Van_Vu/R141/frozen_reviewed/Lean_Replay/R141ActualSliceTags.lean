import R141ActualSliceCertificate
namespace R141ActualSliceTags
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def nearDistance (l h z:K):K:=open Classical in if z-l≤h-z then z-l else h-z
theorem near_distance_bounds (l h z W:K)(hl:l<z)(hh:z<h)(hW:h-l≤W):
 0<nearDistance l h z∧nearDistance l h z≤W∧nearDistance l h z≤z-l∧nearDistance l h z≤h-z∧
 (nearDistance l h z=z-l∨nearDistance l h z=h-z):=by
 unfold nearDistance
 split <;> grind
noncomputable def coarseTag (sup:SupExists (K:=K))(d:Nat)(x:K):Nat:=open Classical in
 if h:0<d∧0<x∧x≤1 then Classical.choose (coarse_bin sup d h.1 x h.2.1 h.2.2) else 0
theorem coarse_tag_bounds (sup:SupExists (K:=K))(d:Nat)(hd:0<d)(x:K)(hx:0<x)(hx1:x≤1):
 coarseScale d (coarseTag sup d x+1)<x∧x≤coarseScale d (coarseTag sup d x):=by
 have h:0<d∧0<x∧x≤1:=⟨hd,hx,hx1⟩
 unfold coarseTag
 rw[dif_pos h]
 exact Classical.choose_spec (coarse_bin sup d hd x hx hx1)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem coarse_next (d i:Nat):coarseScale (K:=K) d (i+1)=coarseScale d 1*coarseScale d i:=by
 unfold coarseScale
 have h:d*denom d*(i+1)=d*denom d+d*denom d*i:=by rw[Nat.mul_succ,Nat.add_comm]
 rw[h,R141PositiveRoots.power_add]
 simp
noncomputable def nearTag (sup:SupExists (K:=K))(n:Nat)(l h z W:K):Nat:=coarseTag sup n (nearDistance l h z*W⁻¹)
noncomputable def areaTag (sup:SupExists (K:=K))(n:Nat)(a W s:K):Nat:=coarseTag sup n (a*W*s⁻¹)
theorem actual_near_tag_bounds (sup:SupExists (K:=K))(n:Nat)(hn:0<n)(l h z W:K)
 (hW:0<W)(hl:l<z)(hh:z<h)(hWidth:h-l≤W):
 let i:=nearTag sup n l h z W
 l≤z-coarseScale (K:=K) n 1*coarseScale n i*W∧z+coarseScale n 1*coarseScale n i*W≤h∧
 (z-l≤coarseScale n i*W∨h-z≤coarseScale n i*W):=by
 dsimp only
 have hi:0<W⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hW
 have hN:=near_distance_bounds l h z W hl hh hWidth
 have hx:0<nearDistance l h z*W⁻¹:=OrderedRing.mul_pos hN.1 hi
 have h1:nearDistance l h z*W⁻¹≤1:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hN.2.1 (show 0≤W⁻¹ by grind)
   grind
 have hb:=coarse_tag_bounds sup n hn _ hx h1
 rw[coarse_next] at hb
 have hL:=OrderedRing.mul_lt_mul_of_pos_right hb.1 hW
 have hU:=OrderedRing.mul_le_mul_of_nonneg_right hb.2 (show 0≤W by grind)
 have e:(nearDistance l h z*W⁻¹)*W=nearDistance l h z:=by grind
 rw[e] at hL hU
 unfold nearTag
 rcases hN.2.2.2.2 with he|he <;> grind
theorem actual_area_tag_bounds (sup:SupExists (K:=K))(n:Nat)(hn:0<n)(a W s:K)
 (ha:0<a)(hW:0<W)(hs:0<s)(hUpper:a≤s*W⁻¹):
 let j:=areaTag sup n a W s
 coarseScale (K:=K) n 1*(coarseScale n j*s*W⁻¹)≤a∧a≤coarseScale n j*s*W⁻¹:=by
 dsimp only
 have hSi:0<s⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hs
 have hWi:0<W⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hW
 have hx:0<a*W*s⁻¹:=OrderedRing.mul_pos (OrderedRing.mul_pos ha hW) hSi
 have h1:a*W*s⁻¹≤1:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hUpper (show 0≤W by grind)
   have he:(s*W⁻¹)*W=s:=by grind
   rw[he] at h
   have hh:=OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤s⁻¹ by grind)
   grind
 have h:=coarse_tag_bounds sup n hn _ hx h1
 rw[coarse_next] at h
 have hL:=OrderedRing.mul_lt_mul_of_pos_right h.1 (OrderedRing.mul_pos hs hWi)
 have hU:=OrderedRing.mul_le_mul_of_nonneg_right h.2 (show 0≤s*W⁻¹ by exact OrderedRing.mul_nonneg (by grind) (by grind))
 have e:(a*W*s⁻¹)*(s*W⁻¹)=a:=by grind
 rw[e] at hL hU
 unfold areaTag
 grind
end R141ActualSliceTags
#print axioms R141ActualSliceTags.actual_near_tag_bounds
#print axioms R141ActualSliceTags.actual_area_tag_bounds

