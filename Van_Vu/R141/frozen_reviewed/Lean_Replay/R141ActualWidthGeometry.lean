import R141ActualWidthFamily
namespace R141ActualWidthGeometry
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def widthConstant (d:Nat)(hi:K):K:=
 4*coeffBound (K:=K) d*((power (2:K)⁻¹ d)⁻¹+1)*(power (2:K)⁻¹ d)⁻¹*power (2:K) d*hi
theorem width_constant_pos (d:Nat)(hi:K)(hhi:0<hi):0<widthConstant d hi:=by
 unfold widthConstant
 let k:=power (2:K)⁻¹ d
 have hk:0<k:=power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _
 have hki:0<k⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hk
 exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (coeff_positive (K:=K) d)) (by grind)) hki) (power_positive _ (by grind) _)) hhi
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_head {d:Nat}(x:V (K:=K) (d+1)):dot (unitV 0) x=x 0:=by rw[dot_comm,dot_unit]
theorem actual_symmetric_width_positive {d:Nat}(M:AffineVolumeModel (d+1) K)(S:V (K:=K) (d+1)→Prop)
 (D:SymmetricData M S)(W:WidthData S (unitV 0)):0<width W:=by
 let p:V (K:=K) (d+1):=scale D.delta (unitV 0)
 let q:=neg p
 have hp:S p:=by
   apply D.box
   intro i
   by_cases h:i=0
   · subst i;unfold p scale unitV Bound;rw[if_pos rfl];have hh:=D.delta_pos;grind
   · unfold p scale unitV Bound;rw[if_neg h];have hh:=D.delta_pos;grind
 have hq:S q:=D.symmetric p hp
 have h1:=W.upper p hp
 have h2:=W.lower q hq
 rw[dot_head,dot_head] at h1 h2
 unfold width
 rw[dot_head,dot_head]
 have hP:p 0=D.delta:=by unfold p scale unitV;rw[if_pos rfl];grind
 have hQ:q 0= -D.delta:=by unfold q neg;rw[hP]
 have hh:=D.delta_pos
 grind
set_option maxHeartbeats 2000000 in
theorem actual_active_width_compare (sup:SupExists (K:=K)){A:Type}{d:Nat}(M:AffineVolumeModel (d+1) K)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:M.valid (Body normal off))
 (x:V (K:=K) (d+1))(_hx:Body normal off x)
 (data:PolarBodyData M normal (shiftOffsets normal off x))
 (u p:V (K:=K) (d+1))(b:K)(hp:Body normal off p)(hMin:∀y,Body normal off y→dot u p≤dot u y)
 (hIn:Capped (Body normal off) u b x)
 (low high:V (K:=K) (d+1))(hLow:Capped (Body normal off) u b low)(hHigh:Capped (Body normal off) u b high)
 (hLower:∀y,Capped (Body normal off) u b y→low 0≤y 0)(hUpper:∀y,Capped (Body normal off) u b y→y 0≤high 0)
 (s hi:K)(hs:0<s)(hhi:0<hi)(hVol:M.vol (Capped (Body normal off) u b)≤hi*s):
 let D:=width_data_from_max (SymRegion (Body normal (shiftOffsets normal off x))) data.sym.maxima (unitV 0)
 let L:=width D
 0<L∧L≤2*(high 0-low 0)∧high 0-low 0≤widthConstant (d+1) hi*(safeRatio s (symmetricVolumeAt M (Body normal off)) x)*L:=by
 dsimp only
 let A0:=Body normal off
 let S:=Body normal (shiftOffsets normal off x)
 let v:=b-dot u x
 let pp:=add (neg x) p
 have hS:S=TransSet (neg x) A0:=shifted_body_eq normal off x
 have hSv:M.valid S:=by rw[hS];exact M.trans_valid _ _ hAv
 have hv:0≤v:=by have h:=hIn.2;unfold v;grind
 have hp':S pp:=by rw[hS];exact ⟨p,hp,rfl⟩
 have hMin':∀y,S y→dot u pp≤dot u y:=by
   intro y hy
   rw[hS] at hy
   obtain ⟨z,hz,rfl⟩:=hy
   unfold pp;rw[dot_add,dot_add]
   have h:=hMin z hz
   grind
 have hEq:Capped S u v=TransSet (neg x) (Capped A0 u b):=by rw[hS];exact (shifted_cap_eq A0 x u b).symm
 let lo:=add (neg x) low
 let hiPt:=add (neg x) high
 have hl:Capped S u v lo:=by rw[hEq];exact ⟨low,hLow,rfl⟩
 have hh:Capped S u v hiPt:=by rw[hEq];exact ⟨high,hHigh,rfl⟩
 let D:WidthData (Capped S u v) (unitV 0):=by
   refine ⟨lo,hiPt,hl,hh,?_,?_⟩
   ·
     intro y hy
     rw[hEq] at hy
     obtain ⟨z,hz,rfl⟩:=hy
     rw[dot_head,dot_head]
     have h:=hLower z hz
     unfold lo add;grind
   ·
     intro y hy
     rw[hEq] at hy
     obtain ⟨z,hz,rfl⟩:=hy
     rw[dot_head,dot_head]
     have h:=hUpper z hz
     unfold hiPt add;grind
 let DS:=width_data_from_max (SymRegion S) data.sym.maxima (unitV 0)
 have hPos:=actual_symmetric_width_positive M _ data.sym DS
 have hD:width D=high 0-low 0:=by unfold width D;dsimp only;rw[dot_head,dot_head];unfold lo hiPt add;grind
 have hVol':M.vol (Capped S u v)≤hi*s:=by rw[hEq,M.trans _ _ (M.cap_valid _ hAv _ _)];exact hVol
 have H:=cap_width_compare sup M S hSv (body_convex _ _) u (unitV 0) v hv pp hp' hMin' data.sym data.sym_pos D DS (hi*s) (OrderedRing.mul_pos hhi hs) hVol'
 dsimp only at H
 rw[hD] at H
 have hSym:M.vol (SymRegion S)=symmetricVolumeAt M A0 x:=by rw[hS];rfl
 have hSymPos:0<symmetricVolumeAt M A0 x:=by rw[←hSym];exact data.sym_pos
 have hRatio:safeRatio s (symmetricVolumeAt M A0) x=s*(M.vol (SymRegion S))⁻¹:=by unfold safeRatio;rw[if_pos hSymPos,hSym]
 change 0<width DS∧width DS≤2*(high 0-low 0)∧high 0-low 0≤widthConstant (d+1) hi*(safeRatio s (symmetricVolumeAt M A0) x)*width DS
 rw[hRatio]
 refine ⟨hPos,H.1,?_⟩
 unfold widthConstant
 grind
end R141ActualWidthGeometry
#print axioms R141ActualWidthGeometry.actual_active_width_compare

