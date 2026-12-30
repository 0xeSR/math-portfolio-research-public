import R141QuantizedMarkIntegral
import R141CapWidthGeometry
namespace R141ActiveCapNormalization
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry SmartMatrixLimit SmartCompactSequence KenyonRealRootStability R141CapWidth
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_axis_single {d:Nat}(u:V (K:=K) d)(j:Fin d)(v:K):
 dot u (fun i=>if i=j then v else 0)=u j*v:=by
 unfold dot
 have he:(fun i=>u i*(if i=j then v else 0))=(fun i=>if i=j then u i*v else 0):=by
   funext i;split <;> grind
 rw[he]
 exact R141QuantizedMarks.finite_delta_sum j (fun i=>u i*v)
theorem support_negative_from_symmetric_box {d:Nat}(S:V (K:=K) d→Prop)(u p:V (K:=K) d)
 (hu:∃j,u j≠0)(δ:K)(hδ:0<δ)(hBox:ContainsBox δ (SymRegion S))
 (hp:∀x,S x→dot u p≤dot u x):dot u p<0:=by
 classical
 obtain ⟨j,hj⟩:=hu
 let v:=fun i:Fin d=>if i=j then (if 0≤u j then -δ else δ) else 0
 have hv:∀i,Bound δ (v i):=by
   intro i;unfold v Bound
   split
   · split<;>grind
   · grind
 have hS:SymRegion S v:=hBox v hv
 have hDot:dot u v<0:=by
   unfold v
   rw[dot_axis_single]
   split
   · have h:=OrderedRing.mul_pos (show 0<u j by grind) hδ
     grind
   · have h:=OrderedRing.mul_pos (show 0< -(u j) by grind) hδ
     grind
 exact Std.lt_of_le_of_lt (hp v hS.1) hDot
theorem normalize_cap_geometry {d:Nat}(M:AffineVolumeModel d K)(S:V (K:=K) d→Prop)
 (hS:M.valid S)(hC:Convex S)(u p:V (K:=K) d)(hp:S p)(hMin:∀x,S x→dot u p≤dot u x)
 (a:K)(ha:0≤a)(hNeg:dot u p<0)(s:K)(_hs:0<s)(hVol:M.vol (Capped S u a)≤s):
 let H:=a-dot u p
 let v:=scale H⁻¹ u
 let b:=a*H⁻¹
 0<H∧b≤1∧(∀x,S x→ -1≤dot v x)∧Capped S v b=Capped S u a∧M.vol (Star S v)≤power (4:K) d*s:=by
 dsimp
 let H:=a-dot u p
 let v:=scale H⁻¹ u
 let b:=a*H⁻¹
 have hH:0<H:=by unfold H;grind
 have hI:0<H⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hH
 have hb:b≤1:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right (show a≤H by unfold H;grind) (Std.le_of_lt hI)
   unfold b
   grind
 have hMin':∀x,S x→ -1≤dot v x:=by
   intro x hx
   have h:=OrderedRing.mul_le_mul_of_nonneg_left (hMin x hx) (Std.le_of_lt hI)
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left (show -H≤dot u p by unfold H;grind) (Std.le_of_lt hI)
   unfold v
   rw[dot_comm,dot_scale,dot_comm x u]
   grind
 have hEq:Capped S v b=Capped S u a:=by
   funext x;apply propext
   constructor
   · intro hx
     refine ⟨hx.1,?_⟩
     have h:=hx.2
     unfold v b at h
     rw[dot_comm,dot_scale,dot_comm x u] at h
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt hH)
     change H*(H⁻¹*dot u x)≤H*(a*H⁻¹) at h1
     have e1:H*(H⁻¹*dot u x)=dot u x:=by have h:=Field.mul_inv_cancel (show H≠0 by grind);grind
     have e2:H*(a*H⁻¹)=a:=by have h:=Field.mul_inv_cancel (show H≠0 by grind);grind
     rwa[e1,e2] at h1
   · intro hx
     refine ⟨hx.1,?_⟩
     unfold v b
     rw[dot_comm,dot_scale,dot_comm x u]
     have hx':dot u x≤a:=hx.2
     have hh:=OrderedRing.mul_le_mul_of_nonneg_left hx' (Std.le_of_lt hI)
     grind
 have hStar:Star S v=Capped S u (3*H):=by
   funext x;apply propext
   constructor
   · intro hx
     refine ⟨hx.1,?_⟩
     have h:=hx.2
     change dot v x≤3 at h
     unfold v at h
     rw[dot_comm,dot_scale,dot_comm x u] at h
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt hH)
     change H*(H⁻¹*dot u x)≤H*3 at h1
     have e1:H*(H⁻¹*dot u x)=dot u x:=by have h:=Field.mul_inv_cancel (show H≠0 by grind);grind
     rw[e1] at h1
     have e2:H*3=3*H:=by grind
     rwa[e2] at h1
   · intro hx
     refine ⟨hx.1,?_⟩
     change dot v x≤3
     unfold v
     rw[dot_comm,dot_scale,dot_comm x u]
     have hx':dot u x≤3*H:=hx.2
     have h:=OrderedRing.mul_le_mul_of_nonneg_left hx' (Std.le_of_lt hI)
     have he:H⁻¹*(3*H)=3:=by grind
     rwa[he] at h
 let T:=Capped S u (dot u p+4*H)
 have hTsub:∀x,Star S v x→T x:=by
   intro x hx
   rw[hStar] at hx
   refine ⟨hx.1,?_⟩
   have h:=hx.2
   unfold H at *
   grind
 have hTvalid:M.valid T:=M.cap_valid _ hS _ _
 have hSv:M.valid (Star S v):=M.cap_valid _ hS _ _
 have hOrig:M.valid (Capped S u a):=M.cap_valid _ hS _ _
 have hTvol:=M.mono _ _ hTvalid (M.trans_valid _ _ (M.dilate_valid _ _ (by grind) hOrig)) (cap_expanded_homothety S hC p u hp a 4 (by grind))
 rw[M.trans _ _ (M.dilate_valid _ _ (by grind) hOrig),M.dilate _ _ (by grind) hOrig] at hTvol
 have hU:=Std.le_trans (M.mono _ _ hSv hTvalid hTsub) hTvol
 exact ⟨hH,hb,hMin',hEq,Std.le_trans hU (OrderedRing.mul_le_mul_of_nonneg_left hVol (Std.le_of_lt (R141PoissonAnalytic.power_positive _ (by grind) _)))⟩
end R141ActiveCapNormalization
#print axioms R141ActiveCapNormalization.support_negative_from_symmetric_box
#print axioms R141ActiveCapNormalization.normalize_cap_geometry

