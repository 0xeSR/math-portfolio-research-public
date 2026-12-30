import R141CutoffSliceBoundedness
namespace R141ElementaryWetDivergence
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement R141GeneralWeightedStep R141ActualIntervalBase R141IntervalBase R141WeightedRecursive R141CutoffMoments R141ActualCapMetadataV2 R141ActualFamilyMoments R141RobustHullCells R141CutoffSliceBoundedness R141ActiveCapNormalization
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def polarSigned {d:Nat}(A:V (K:=K) d→Prop)(p:V (K:=K) d):Prop:=PBody A p∨PBody A (neg p)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem polar_signed_sym {d:Nat}(A:V (K:=K) d→Prop):Symmetric (polarSigned A):=by
 intro p hp
 have e:neg (neg p)=p:=by funext i;unfold neg;grind
 exact Or.elim hp (fun h=>Or.inr (by rwa[e])) Or.inl
theorem polar_inner_box {d:Nat}(A:V (K:=K) d→Prop)(R:K)(hR:0<R)(hBox:Box R A):
 ContainsBox ((((d+1:Nat):K)*R)⁻¹) (PBody A):=by
 let c:K:=(((d+1:Nat):K)*R)⁻¹
 have hc:0<c:=Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos (cast_succ_positive d) hR)
 intro p hp y hy
 have hD:Bound ((d:K)*(c*R)) (dot p y):=by
   unfold dot
   exact bounded_sum _ _ (fun i=>bounded_mul _ _ _ _ (hp i) (hBox y hy i))
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right (show (d:K)≤((d+1:Nat):K) by grind) (OrderedRing.mul_nonneg (Std.le_of_lt hc) (Std.le_of_lt hR))
 have he:((d+1:Nat):K)*(c*R)=1:=by
   unfold c
   have hN:((d+1:Nat):K)*R≠0:=by grind
   grind
 rw[he] at hM
 have hL:=hD.1
 grind
theorem polar_outer_box {d:Nat}(A:V (K:=K) d→Prop)(δ:K)(hδ:0<δ)(hBox:ContainsBox δ (SymRegion A)):
 Box (2*δ⁻¹) (PBody A):=by
 intro p hp i
 have h1:SymRegion A (scale δ (unitV i)):=by
   apply hBox
   intro j
   by_cases h:j=i
   · subst j;unfold scale unitV Bound;rw[if_pos rfl];grind
   · unfold scale unitV Bound;rw[if_neg h];grind
 have h2:=h1.2
 have ha:=hp _ h1.1
 have hb:=hp _ h2
 rw[dot_scale,dot_unit] at ha
 rw[dot_neg,dot_scale,dot_unit] at hb
 have hI:0<δ⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hδ
 have hA:=OrderedRing.mul_le_mul_of_nonneg_right ha (Std.le_of_lt hI)
 have hB:=OrderedRing.mul_le_mul_of_nonneg_right hb (Std.le_of_lt hI)
 have hn:δ≠0:=by grind
 have he:δ*p i*δ⁻¹=p i:=by have h:=Field.mul_inv_cancel hn;grind
 have he':-(δ*p i)*δ⁻¹= -(p i):=by rw[Ring.neg_mul,he]
 rw[he] at hA
 rw[he'] at hB
 unfold Bound
 grind
theorem polar_signed_max {d:Nat}(sup:SupExists (K:=K))(A:V (K:=K) d→Prop)(δ:K)(hδ:0<δ)(hBox:ContainsBox δ (SymRegion A)):
 MaxLinear (polarSigned A):=by
 let n:=fun y:{y // A y}=>y.val
 let b:=fun _:{y // A y}=>(2:K)
 have he:PBody A=Body n b:=(pbody_as_body A)
 have hB:Box (2*δ⁻¹) (Body n b):=by rw[←he];exact polar_outer_box A δ hδ hBox
 have h0:PBody A zeroV:=by
   intro y hy
   rw[dot_comm];unfold dot zeroV
   have e:(fun i=>y i*0)=(fun _=>0):=by funext i;grind
   rw[e,sum_zero];grind
 have hB0:Body n b zeroV:=by rwa[←he]
 have hR:0≤2*δ⁻¹:=Std.le_of_lt (OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr hδ))
 intro f hf
 let u:=fun i=>f (unitV i)
 obtain ⟨p,hp,hP⟩:=body_support_max sup n b zeroV u _ hR hB hB0
 obtain ⟨q,hq,hQ⟩:=body_support_max sup n b zeroV (neg u) _ hR hB hB0
 have hp':PBody A p:=by rwa[he]
 have hq':PBody A q:=by rwa[he]
 have hF:∀x,PBody A x→f x≤f p:=by
   intro x hx
   rw[linear_scalar_dot f hf x,linear_scalar_dot f hf p]
   exact hP x (by rwa[←he])
 have hG:∀x,PBody A x→f (neg x)≤f (neg q):=by
   intro x hx
   have H:=hQ x (by rwa[←he])
   rw[dot_comm (neg u) x,dot_neg,dot_comm x u,dot_comm (neg u) q,dot_neg,dot_comm q u] at H
   rw[linear_scalar_dot f hf (neg x),linear_scalar_dot f hf (neg q),dot_neg,dot_neg]
   exact H
 have hNeg:polarSigned A (neg q):=Or.inr (by
   have e:neg (neg q)=q:=by funext i;unfold neg;grind
   rw[e];exact hq')
 by_cases h:f (neg q)≤f p
 · refine ⟨p,Or.inl hp',?_⟩
   intro x hx
   rcases hx with hx|hx
   · exact hF x hx
   · have H:=hG (neg x) hx
     have e:neg (neg x)=x:=by funext i;unfold neg;grind
     rw[e] at H
     exact Std.le_trans H h
 · refine ⟨neg q,hNeg,?_⟩
   intro x hx
   rcases hx with hx|hx
   · exact Std.le_trans (hF x hx) (by grind)
   · have H:=hG (neg x) hx
     have e:neg (neg x)=x:=by funext i;unfold neg;grind
     rwa[e] at H
theorem signed_polar_frame_exists {d:Nat}(sup:SupExists (K:=K))(A:V (K:=K) d→Prop)(R δ:K)
 (hR:0<R)(hB:Box R A)(hδ:0<δ)(hSym:ContainsBox δ (SymRegion A)):
 ∃F:Frame (K:=K) d,(∀i,polarSigned A (F.synth (unitV i)))∧
  (∀p,polarSigned A p→∀i,Bound (coeffBound d) (F.coord p i)):=by
 let c:K:=(((d+1:Nat):K)*R)⁻¹
 have hc:0<c:=Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos (cast_succ_positive d) hR)
 obtain ⟨F,hF,hC⟩:=frame_exists d (polarSigned A) c hc (polar_signed_sym A) (fun p hp=>Or.inl (polar_inner_box A R hR hB p hp)) (polar_signed_max sup A δ hδ hSym)
 exact ⟨F,hF,hC⟩
theorem signed_sum_coordinate_bound {d:Nat}(f:Fin d→K)(h:∀i,-2≤f i)(hSum:sumV f≤0)(j:Fin d):
 Bound (2*((d+1:Nat):K)) (f j):=by
 classical
 let g:=fun i:Fin d=>unitV j i*(f j+2)-2
 have hG:∀i,g i≤f i:=by
   intro i
   unfold g unitV
   by_cases hi:i=j
   · subst i;rw[if_pos rfl];grind
   · rw[if_neg hi];have hh:=h i;grind
 have hE:g=(fun i=>unitV j i*(f j+2)+(-2)):=by funext i;unfold g;grind
 have hM:=R141Packing.sum_le g f hG
 rw[hE,sumV_add,unit_sum,sum_const] at hM
 have hF:=h j
 have hD:0≤(d:K):=R141AdmissibleCoupling.nat_nonneg _
 unfold Bound
 grind
theorem body_normal_offset_pos {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)
 (h0:Body normal off zeroV)(δ:K)(hδ:0<δ)(hBox:ContainsBox δ (SymRegion (Body normal off)))(a:A)
 (hu:∃j,normal a j≠0):0<off a:=by
 have hZ:dot (normal a) zeroV=0:=by
   unfold dot zeroV
   have e:(fun i=>normal a i*0)=(fun _=>0):=by funext i;grind
   rw[e,sum_zero]
 have ha:=h0 a
 unfold height at ha
 rw[hZ] at ha
 apply Classical.byContradiction
 intro hn
 have hEq:off a=0:=by grind
 have hMin:∀x,Body normal off x→dot (normal a) zeroV≤dot (normal a) x:=by
   intro x hx
   have H:=hx a
   unfold height at H
   rw[hEq] at H
   rw[hZ]
   grind
 have hNeg:=support_negative_from_symmetric_box (Body normal off) (normal a) zeroV hu δ hδ hBox hMin
 rw[hZ] at hNeg
 exact Std.lt_irrefl hNeg
noncomputable def capSymConstant (d:Nat):K:=
 power (4*((d+1:Nat):K)) d*(power (2*((((d+1:Nat):K)*coeffBound d)⁻¹)) d)⁻¹
theorem cap_sym_constant_pos (d:Nat):0<(capSymConstant (K:=K) d):=by
 unfold capSymConstant
 have hD:=cast_succ_positive (K:=K) d
 have hC:=coeff_positive (K:=K) d
 have hI:=Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos hD hC)
 exact OrderedRing.mul_pos (power_positive _ (OrderedRing.mul_pos (by grind) hD) _) (Field.IsOrdered.inv_pos_iff.mpr (power_positive _ (OrderedRing.mul_pos (by grind) hI) _))
set_option maxHeartbeats 2000000 in
theorem centered_cap_symmetry_bound (sup:SupExists (K:=K)){A:Type}{d:Nat}(M:AffineVolumeModel d K)(L:LinearVolume M)
 (normal:A→V (K:=K) d)(off:A→K)(hAv:M.valid (Body normal off))(h0:Body normal off zeroV)
 (R δ:K)(hR:0<R)(hB:Box R (Body normal off))(hδ:0<δ)(hBox:ContainsBox δ (SymRegion (Body normal off))):
 ∃u:V (K:=K) d,M.vol (Capped (Body normal off) u 0)≤capSymConstant d*M.vol (SymRegion (Body normal off)):=by
 classical
 let A0:=Body normal off
 obtain ⟨F,hF,hCoord⟩:=signed_polar_frame_exists sup A0 R δ hR hB hδ hBox
 let G:=dualFrame F
 let c:K:=(((d+1:Nat):K)*coeffBound d)⁻¹
 let C:=2*((d+1:Nat):K)
 have hc:0<c:=Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos (cast_succ_positive _) (coeff_positive _))
 have hC:0<C:=OrderedRing.mul_pos (by grind) (cast_succ_positive _)
 let sg:=fun i:Fin d=>if PBody A0 (F.synth (unitV i)) then (1:K) else -1
 have hSign:∀i,sg i=1∨sg i= -1:=by intro i;unfold sg;split<;>grind
 have hP:∀i,PBody A0 (scale (sg i) (F.synth (unitV i))) :=by
   intro i
   unfold sg
   split
   · next h=>
     have he:scale 1 (F.synth (unitV i))=F.synth (unitV i):=by funext j;unfold scale;grind
     rwa[he]
   · next h=>
     have he:scale (-1:K) (F.synth (unitV i))=neg (F.synth (unitV i)):=by funext j;unfold scale neg;grind
     rw[he]
     exact (hF i).resolve_left h
 let u:=VecSum (fun i=>scale (sg i) (F.synth (unitV i)))
 let D:=Capped A0 u 0
 have hDv:M.valid D:=M.cap_valid _ hAv _ _
 have hS:M.valid (SymRegion A0):=affine_inter_valid M _ _ hAv (M.neg_valid _ hAv)
 have hDSub:∀x,D x→Image G.synth (Cube C) x:=by
   intro x hx
   let y:=G.coord x
   have hDot:∀i,dot (F.synth (unitV i)) x=y i:=by
     intro i;unfold y G dualFrame dualCoord;dsimp only;rw[dot_comm]
   let f:=fun i=>sg i*y i
   have hf:∀i,-2≤f i:=by
     intro i
     have H:=hP i x hx.1
     rw[dot_comm,dot_scale,dot_comm,hDot] at H
     exact H
   have hSum:sumV f≤0:=by
     have H:=hx.2
     change dot u x≤0 at H
     rw[dot_comm] at H
     unfold u at H
     rw[linear_scalar_sum _ (dot_linear x)] at H
     have he:(fun i=>dot x (scale (sg i) (F.synth (unitV i))))=f:=by funext i;rw[dot_scale,dot_comm,hDot]
     rwa[he] at H
   refine ⟨y,?_,G.inverse_right x⟩
   intro i
   have H:=signed_sum_coordinate_bound f hf hSum i
   rcases hSign i with hs|hs
   · unfold f at H
     rw[hs,Semiring.one_mul] at H
     exact H
   · unfold f at H
     rw[hs] at H
     unfold Bound at *
     grind
 have hSSub:∀x,Image G.synth (Cube c) x→SymRegion A0 x:=by
   intro x hx
   have hRadius:=polar_cube_inner (polarSigned A0) F hCoord x hx
   have H:∀p,PBody A0 p→Bound 1 (dot x p):=fun p hp=>hRadius p (Or.inl hp)
   constructor <;> intro a
   · by_cases hu:∃j,normal a j≠0
     · have ho:0<off a:=body_normal_offset_pos normal off h0 δ hδ hBox a hu
       let p:=scale (off a)⁻¹ (normal a)
       have hp:PBody A0 p:=by
         intro y hy
         have h:=hy a
         unfold height at h
         have hh:=OrderedRing.mul_le_mul_of_nonneg_right (show -(off a)≤dot (normal a) y by grind) (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt ho))
         unfold p
         rw[dot_comm,dot_scale,dot_comm]
         have hn:off a≠0:=by grind
         grind
       have h:=H p hp
       unfold p at h
       rw[dot_scale] at h
       rw[dot_comm] at h
       have hL:=OrderedRing.mul_le_mul_of_nonneg_right h.1 (Std.le_of_lt ho)
       have hn:off a≠0:=by grind
       have he:(off a)⁻¹*dot (normal a) x*off a=dot (normal a) x:=by have hi:=Field.mul_inv_cancel hn;grind
       rw[he] at hL
       unfold height
       grind
     · have hN:∀i,normal a i=0:=fun i=>by apply Classical.byContradiction;intro h;exact hu ⟨i,h⟩
       have hD:∀y:V (K:=K) d,dot (normal a) y=0:=by
         intro y;unfold dot
         have he:(fun i=>normal a i*y i)=(fun _=>0):=by funext i;rw[hN];grind
         rw[he,sum_zero]
       have h:=h0 a
       unfold height at h ⊢
       rw[hD] at h ⊢
       exact h
   · by_cases hu:∃j,normal a j≠0
     · have ho:0<off a:=body_normal_offset_pos normal off h0 δ hδ hBox a hu
       let p:=scale (off a)⁻¹ (normal a)
       have hp:PBody A0 p:=by
         intro y hy
         have h:=hy a
         unfold height at h
         have hh:=OrderedRing.mul_le_mul_of_nonneg_right (show -(off a)≤dot (normal a) y by grind) (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt ho))
         unfold p
         rw[dot_comm,dot_scale,dot_comm]
         have hn:off a≠0:=by grind
         grind
       have h:=H p hp
       unfold p at h
       rw[dot_scale] at h
       rw[dot_comm] at h
       have hL:=OrderedRing.mul_le_mul_of_nonneg_right h.2 (Std.le_of_lt ho)
       have hn:off a≠0:=by grind
       have he:(off a)⁻¹*dot (normal a) x*off a=dot (normal a) x:=by have hi:=Field.mul_inv_cancel hn;grind
       rw[he] at hL
       unfold height
       rw[dot_neg]
       grind
     · have hN:∀i,normal a i=0:=fun i=>by apply Classical.byContradiction;intro h;exact hu ⟨i,h⟩
       have hD:∀y:V (K:=K) d,dot (normal a) y=0:=by
         intro y;unfold dot
         have he:(fun i=>normal a i*y i)=(fun _=>0):=by funext i;rw[hN];grind
         rw[he,sum_zero]
       have h:=h0 a
       unfold height at h ⊢
       rw[hD] at h ⊢
       exact h
 have hUpper:=M.mono D (Image G.synth (Cube C)) hDv (L.image_valid G _ (L.cube_valid C (Std.le_of_lt hC))) hDSub
 rw[L.image_volume G _ (L.cube_valid C (Std.le_of_lt hC)),L.cube_volume C (Std.le_of_lt hC)] at hUpper
 have hLower:=M.mono (Image G.synth (Cube c)) (SymRegion A0) (L.image_valid G _ (L.cube_valid c (Std.le_of_lt hc))) hS hSSub
 rw[L.image_volume G _ (L.cube_valid c (Std.le_of_lt hc)),L.cube_volume c (Std.le_of_lt hc)] at hLower
 have hCC:0<capSymConstant (K:=K) d:=cap_sym_constant_pos d
 have hPow:0<power (2*c) d:=power_positive _ (OrderedRing.mul_pos (by grind) hc) _
 have hN:power (2*c) d≠0:=by grind
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left hLower (Std.le_of_lt hCC)
 have he:capSymConstant (K:=K) d*(L.factor G*power (2*c) d)=L.factor G*power (2*C) d:=by
   unfold capSymConstant
   change power (4*((d+1:Nat):K)) d*(power (2*c) d)⁻¹*(L.factor G*power (2*c) d)=L.factor G*power (2*C) d
   have e:2*C=4*((d+1:Nat):K):=by unfold C;grind
   rw[e]
   grind
 rw[he] at hM
 exact ⟨u,Std.le_trans hUpper hM⟩
theorem actual_cap_from_symmetry (sup:SupExists (K:=K)){A:Type}{d:Nat}(M:AffineVolumeModel d K)(L:LinearVolume M)
 (normal:A→V (K:=K) d)(off:A→K)(hAv:M.valid (Body normal off))(R:K)(hR:0<R)(hB:Box R (Body normal off))
 (x:V (K:=K) d)(hx:Body normal off x)(data:PolarBodyData M normal (shiftOffsets normal off x)):
 ∃u:V (K:=K) d,M.vol (Capped (Body normal off) u (dot u x))≤capSymConstant d*symmetricVolumeAt M (Body normal off) x:=by
 let A0:=Body normal off
 let S:=Body normal (shiftOffsets normal off x)
 have he:S=TransSet (neg x) A0:=shifted_body_eq normal off x
 have hSv:M.valid S:=by rw[he];exact M.trans_valid _ _ hAv
 have h0:S zeroV:=by
   rw[he]
   refine ⟨x,hx,?_⟩
   funext i;unfold add neg zeroV;grind
 have hR2:Box (2*R) S:=by
   intro y hy i
   rw[he] at hy
   obtain ⟨p,hp,hEq⟩:=hy
   have h1:=hB p hp i
   have h2:=hB x hx i
   have H:=congrArg (fun v:V (K:=K) d=>v i) hEq
   unfold Bound add neg at *
   grind
 obtain ⟨u,hu⟩:=centered_cap_symmetry_bound sup M L normal (shiftOffsets normal off x) hSv h0 (2*R) data.sym.delta (by grind) hR2 data.sym.delta_pos data.sym.box
 have hEq:Capped S u 0=TransSet (neg x) (Capped A0 u (dot u x)):=by
   rw[he,shifted_cap_eq]
   have h:dot u x-dot u x=0:=by grind
   rw[h]
 change M.vol (Capped S u 0)≤capSymConstant d*M.vol (SymRegion S) at hu
 rw[hEq,M.trans _ _ (M.cap_valid _ hAv _ _),he] at hu
 exact ⟨u,hu⟩
end R141ElementaryWetDivergence
#print axioms R141ElementaryWetDivergence.centered_cap_symmetry_bound
#print axioms R141ElementaryWetDivergence.actual_cap_from_symmetry
