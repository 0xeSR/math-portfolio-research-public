import R141ActualSectionGeometry
import R141PointwiseMultiplicity
import R141GeneralCapFamilies
import R141WeightedDimensionStep
namespace R141ActualSliceData
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem test_center_symmetric_volume {A:Type}{d:Nat}(M:AffineVolumeModel d K)(normal:A→V (K:=K) d)(off:A→K)(hAv:M.valid (Body normal off))
 (T:V (K:=K) d→Prop)(hT:M.valid T)(hSub:∀x,T x→Body normal off x)
 (z:V (K:=K) d)(_hZ:T z)(hsym:∀v,T (add z v)→T (sub z v)):
 M.vol T≤symmetricVolumeAt M (Body normal off) z:=by
 let U:=TransSet (neg z) T
 have hU:M.valid U:=M.trans_valid _ _ hT
 have hS:M.valid (SymRegion (TransSet (neg z) (Body normal off))):=by rw[centered_sym_eq_shape];exact shape_valid M normal off z hAv
 have hC:∀v,U v→SymRegion (TransSet (neg z) (Body normal off)) v:=by
   intro v hv
   obtain ⟨x,hx,he⟩:=hv
   have hxEq:x=add z v:=by funext i;have h:=congrArg (fun q:V (K:=K) d=>q i) he;simp only[add,neg] at h ⊢;grind
   have hx':T (add z v):=by rw[←hxEq];exact hx
   refine ⟨⟨x,hSub x hx,he⟩,sub z v,hSub _ (hsym v hx'),?_⟩
   funext i;simp only[add,sub,neg];grind
 have h:=M.mono _ _ hU hS hC
 have he:M.vol U=M.vol T:=M.trans _ _ hT
 rw[he] at h
 exact h
theorem actual_lift_ratio_algebra (s W δ R μ k L a b w h ai:K)
 (hs:0<s)(hW:0<W)(hδ:0<δ)(hR:0<R)(hμ:0<μ)(hk:0<k)(hL:0<L)(ha:a=R*s*W⁻¹)(hb:0<b)(hw:0<w)
 (hNear:μ*δ*W≤h)(hArea:ai≤a)(hLift:h*k*b*b≤L*ai*w):
 s*w⁻¹≤(L*k⁻¹*μ⁻¹)*(δ*R)⁻¹*((a*b⁻¹)*(a*b⁻¹)):=by
 have ha0:0<a:=by rw[ha];exact OrderedRing.mul_pos (OrderedRing.mul_pos hR hs) (Field.IsOrdered.inv_pos_iff.mpr hW)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hNear (Std.le_of_lt hk)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 (Std.le_of_lt hb)
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right h2 (Std.le_of_lt hb)
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left hArea (Std.le_of_lt hL)
 have h5:=OrderedRing.mul_le_mul_of_nonneg_right h4 (Std.le_of_lt hw)
 have h6:μ*δ*W*k*b*b≤L*a*w:=Std.le_trans (Std.le_trans h3 hLift) h5
 have hC:0<μ*δ*W*k*b*b*w:=OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hμ hδ) hW) hk) hb) hb) hw
 -- multiply inequality by positive factor s/(μδWkb²w).
 let c:=s*(μ*δ*W*k*b*b*w)⁻¹
 have hc:0<c:=OrderedRing.mul_pos hs (Field.IsOrdered.inv_pos_iff.mpr hC)
 have h7:=OrderedRing.mul_le_mul_of_nonneg_right h6 (Std.le_of_lt hc)
 have e1:μ*δ*W*k*b*b*c=s*w⁻¹:=by
   unfold c
   rw[Field.inv_mul,Field.inv_mul,Field.inv_mul,Field.inv_mul,Field.inv_mul,Field.inv_mul]
   grind
 have e2:L*a*w*c=(L*k⁻¹*μ⁻¹)*(δ*R)⁻¹*((a*b⁻¹)*(a*b⁻¹)):=by
   unfold c
   rw[Field.inv_mul,Field.inv_mul,Field.inv_mul,Field.inv_mul,Field.inv_mul,Field.inv_mul,Field.inv_mul,ha]
   grind
 rwa[e1,e2] at h7
theorem actual_test_lift_inverse (s W δ R μ k L a b w h ai c:K)
 (hs:0<s)(hW:0<W)(hδ:0<δ)(hR:0<R)(hμ:0<μ)(hk:0<k)(hL:0<L)(ha:a=R*s*W⁻¹)(hc:0<c)
 (hNear:μ*δ*W≤h)(hArea:ai≤a)(hB:c*a≤b)(hLift:h*k*b*b≤L*ai*w)(hw:0≤w):
 0<w∧s*w⁻¹≤(L*k⁻¹*μ⁻¹*c⁻¹*c⁻¹)*(δ*R)⁻¹:=by
 have ha0:0<a:=by rw[ha];exact OrderedRing.mul_pos (OrderedRing.mul_pos hR hs) (Field.IsOrdered.inv_pos_iff.mpr hW)
 have hb:0<b:=Std.lt_of_lt_of_le (OrderedRing.mul_pos hc ha0) hB
 have hh:0<h:=Std.lt_of_lt_of_le (OrderedRing.mul_pos (OrderedRing.mul_pos hμ hδ) hW) hNear
 have hPos:0<h*k*b*b:=OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hh hk) hb) hb
 have hw':0<w:=by
   by_cases h:0<w
   · exact h
   · have he:w=0:=by grind
     rw[he] at hLift
     grind
 have h:=actual_lift_ratio_algebra s W δ R μ k L a b w h ai hs hW hδ hR hμ hk hL ha hb hw' hNear hArea hLift
 have hInv:=inverse_order (c*a) b (OrderedRing.mul_pos hc ha0) hB
 have hA:=OrderedRing.mul_le_mul_of_nonneg_left hInv (Std.le_of_lt ha0)
 have he:a*(c*a)⁻¹=c⁻¹:=by rw[Field.inv_mul];grind
 rw[he] at hA
 have hAb0:0≤a*b⁻¹:=OrderedRing.mul_nonneg (Std.le_of_lt ha0) (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hb))
 have hc0:0≤c⁻¹:=Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hc)
 have hSq:=OrderedRing.mul_le_mul_of_nonneg_left hA hAb0
 have hSq2:=OrderedRing.mul_le_mul_of_nonneg_right hA hc0
 have hSq3:(a*b⁻¹)*(a*b⁻¹)≤c⁻¹*c⁻¹:=by exact Std.le_trans hSq hSq2
 have hK0:0≤(L*k⁻¹*μ⁻¹)*(δ*R)⁻¹:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Std.le_of_lt hL) (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hk))) (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hμ))) (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos hδ hR)))
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left hSq3 hK0
 exact ⟨hw',Std.le_trans h (by grind)⟩
structure CenteredSectionData {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(y:V (K:=K) d) where
 local_max:MaxLinear (TransSet (neg y) A)
 sym_valid:M.valid (SymRegion (TransSet (neg y) A))
 δ:K
 δ_pos:0<δ
 inner:ContainsBox δ (SymRegion (TransSet (neg y) A))
 sym_max:MaxLinear (SymRegion (TransSet (neg y) A))
def liftK (d:Nat):K:=power (2:K)⁻¹ d
def liftL (d:Nat):K:=let k:=liftK (K:=K) d; (1+4*coeffBound (K:=K) d*(k⁻¹+1)*k⁻¹)*power (2:K) d
def liftConstant (d:Nat):K:=liftL (K:=K) d*(liftK (K:=K) d)⁻¹*(coarseScale (K:=K) (d+1) 1)⁻¹
theorem lift_constants_positive (d:Nat):0<liftK (K:=K) d∧0<liftL (K:=K) d∧0<liftConstant (K:=K) d:=by
 let k:=liftK (K:=K) d
 have hk:0<k:=R141PoissonAnalytic.power_positive _ (by grind) _
 have hi:0<k⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hk
 have hG:=OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (show (0:K)<4 by grind) (coeff_positive (K:=K) d)) (show 0<k⁻¹+1 by grind)) hi
 have hL:0<liftL (K:=K) d:=by
   unfold liftL
   exact OrderedRing.mul_pos (by grind) (R141PoissonAnalytic.power_positive _ (by grind) _)
 exact ⟨hk,hL,OrderedRing.mul_pos (OrderedRing.mul_pos hL hi) (Field.IsOrdered.inv_pos_iff.mpr (coarse_positive _ _))⟩
theorem actual_slice_point_lift_ratio (sup:SupExists (K:=K)){A:Type}{d:Nat}
 (M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(V0:HorizontalVolume M N)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (u:V (K:=K) (d+1))(b z:K)(y:V (K:=K) d)(hy:Section (Capped (Body normal off) u b) z y)
 (lo hi:V (K:=K) (d+1))(hlo:Capped (Body normal off) u b lo)(hhi:Capped (Body normal off) u b hi)
 (s W:K)(hs:0<s)(hW:0<W)(i j:Nat)
 (hL:lo 0≤z-(coarseScale (K:=K) (d+1) 1*coarseScale (d+1) i*W))
 (hU:z+(coarseScale (K:=K) (d+1) 1*coarseScale (d+1) i*W)≤hi 0)
 (hSliceVol:0<M.vol (Section (Capped (Body normal off) u b) z))
 (hArea:M.vol (Section (Capped (Body normal off) u b) z)≤coarseScale (d+1) j*s*W⁻¹)
 (hBVol:0<symmetricVolumeAt M (Section (Body normal off) z) y)
 (D:CenteredSectionData M (Section (Body normal off) z) y):
 let w:=symmetricVolumeAt N (Body normal off) (joinV z y)
 let v:=symmetricVolumeAt M (Section (Body normal off) z) y
 let a:=coarseScale (d+1) j*s*W⁻¹
 0<w ∧ s*w⁻¹≤liftConstant (K:=K) d*(coarseScale (d+1) i*coarseScale (d+1) j)⁻¹*((a*v⁻¹)*(a*v⁻¹)):=by
 dsimp
 let μ:=coarseScale (K:=K) (d+1) 1
 let δ:=coarseScale (K:=K) (d+1) i
 let R:=coarseScale (K:=K) (d+1) j
 let h:=μ*δ*W
 let a:=R*s*W⁻¹
 let k:=liftK (K:=K) d
 let L:=liftL (K:=K) d
 let w:=symmetricVolumeAt N (Body normal off) (joinV z y)
 let v:=symmetricVolumeAt M (Section (Body normal off) z) y
 have hμ:0<μ:=coarse_positive _ _
 have hδ:0<δ:=coarse_positive _ _
 have hR:0<R:=coarse_positive _ _
 have hh:0<h:=OrderedRing.mul_pos (OrderedRing.mul_pos hμ hδ) hW
 have hLift:=actual_cap_slice_lift sup M N V0 normal off hAv u b z y hy lo hi hlo hhi h hh hL hU hSliceVol D.local_max D.sym_valid hBVol D.δ D.δ_pos D.inner D.sym_max
 change h*k*v*v≤L*M.vol (Section (Capped (Body normal off) u b) z)*w at hLift
 have hw:0≤w:=by
   unfold w symmetricVolumeAt
   rw[centered_sym_eq_shape]
   exact N.nonneg _ (shape_valid N normal off _ hAv)
 have hk:0<k:=(lift_constants_positive (K:=K) d).1
 have hLP:0<L:=(lift_constants_positive (K:=K) d).2.1
 have hw':0<w:=by
   by_cases hw':0<w
   · exact hw'
   · have he:w=0:=by grind
     rw[he] at hLift
     have hPos:=OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hh hk) hBVol) hBVol
     grind
 exact ⟨hw',actual_lift_ratio_algebra s W δ R μ k L a v w h _ hs hW hδ hR hμ hk hLP rfl hBVol hw' (Std.le_refl _) hArea hLift⟩
end R141ActualSliceData
#print axioms R141ActualSliceData.test_center_symmetric_volume
#print axioms R141ActualSliceData.actual_lift_ratio_algebra
#print axioms R141ActualSliceData.actual_test_lift_inverse

#print axioms R141ActualSliceData.actual_slice_point_lift_ratio

