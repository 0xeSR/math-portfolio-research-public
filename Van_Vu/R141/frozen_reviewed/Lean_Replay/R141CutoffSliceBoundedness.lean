import R141ActualFamilyMoments
namespace R141CutoffSliceBoundedness
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement R141GeneralWeightedStep R141ActualIntervalBase R141IntervalBase R141WeightedRecursive R141CutoffMoments R141ActualCapMetadataV2 R141ActualFamilyMoments
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
structure HorizontalUpperVolume {d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K) where
 slice_upper:∀A,N.valid A→∀l u c,l≤u→0≤c→(∀x,A x→l≤x 0∧x 0≤u)→
   (∀z,l≤z→z≤u→M.vol (Section A z)≤c)→N.vol A≤(u-l)*c
theorem symmetric_slice_area_bound {d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(F:HorizontalVolume M N)
 (S:V (K:=K) (d+1)→Prop)(hSv:N.valid S)(hC:Convex S)(hS:Symmetric S)(z:K):
 M.vol (Section S z)≤power (2:K) d*M.vol (Section S 0):=by
 let A:=Section S z
 let B:=Section S 0
 have hA:M.valid A:=F.section_valid _ hSv _
 have hB:M.valid B:=F.section_valid _ hSv _
 by_cases h:∃y,A y
 · obtain ⟨y0,hy0⟩:=h
   let q:K:=(2:K)⁻¹
   have hq:0<q:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   let T:=TransSet (scale q (neg y0)) (DilSet q A)
   have hD:=M.dilate_valid q A (Std.le_of_lt hq) hA
   have hT:M.valid T:=M.trans_valid _ _ hD
   have hSub:∀v,T v→B v:=by
     intro v hv
     obtain ⟨w,⟨y,hy,rfl⟩,rfl⟩:=hv
     have h1:S (joinV z y):=hy
     have h2:=hS (joinV z y0) hy0
     have hh:=hC (joinV z y) (neg (joinV z y0)) q (by grind) (by unfold q;grind) h1 h2
     have he:mix q (joinV z y) (neg (joinV z y0))=joinV 0 (add (scale q (neg y0)) (scale q y)):=by
       apply vec_head_tail_ext
       · unfold mix neg;rw[join_head,join_head,join_head];unfold q;grind
       · funext i;unfold tailV mix neg add scale;rw[join_tail,join_tail,join_tail];unfold q;grind
     rwa[he] at hh
   have H:=M.mono T B hT hB hSub
   unfold T at H
   rw[M.trans _ _ hD,M.dilate _ _ (Std.le_of_lt hq) hA] at H
   have hp:0<power (2:K) d:=power_positive _ (by grind) _
   have hM:=OrderedRing.mul_le_mul_of_nonneg_left H (Std.le_of_lt hp)
   have hE:power (2:K) d*power q d=1:=by unfold q;rw[R141PositiveRoots.power_inverse (2:K) (by grind),Field.mul_inv_cancel (by grind)]
   rw[←Semiring.mul_assoc,hE,Semiring.one_mul] at hM
   exact hM
 · have hV:M.vol A=0:=by
     by_cases h0:0<M.vol A
     · exact False.elim (h (positive_volume_nonempty M A hA h0))
     · have hN:=M.nonneg A hA;grind
   change M.vol A≤power (2:K) d*M.vol B
   rw[hV]
   exact OrderedRing.mul_nonneg (Std.le_of_lt (power_positive _ (by grind) _)) (M.nonneg B hB)
theorem central_section_lower {d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)
 (F:HorizontalVolume M N)(U:HorizontalUpperVolume M N)(S:V (K:=K) (d+1)→Prop)
 (hSv:N.valid S)(hC:Convex S)(hS:Symmetric S)(R:K)(hR:0<R)(hBox:Box R S):
 N.vol S≤2*R*power (2:K) d*M.vol (Section S 0):=by
 let c:=power (2:K) d*M.vol (Section S 0)
 have hc:0≤c:=OrderedRing.mul_nonneg (Std.le_of_lt (power_positive _ (by grind) _)) (M.nonneg _ (F.section_valid _ hSv _))
 have H:=U.slice_upper S hSv (-R) R c (by grind) hc (fun x hx=>hBox x hx 0) (fun z _ _=>symmetric_slice_area_bound M N F S hSv hC hS z)
 unfold c at H
 grind
theorem centered_sym_section_eq {A:Type}{d:Nat}(normal:A→V (K:=K) (d+1))(off:A→K)(x:V (K:=K) (d+1)):
 Section (SymRegion (TransSet (neg x) (Body normal off))) 0=
 SymRegion (TransSet (neg (tailV x)) (Section (Body normal off) (x 0))):=by
 let nz:=fun a=>tailV (normal a)
 let bz:=fun a=>off a+normal a 0*x 0
 have hRhs:SymRegion (TransSet (neg (tailV x)) (Section (Body normal off) (x 0)))=Shape nz bz (tailV x):=by
   rw[section_body_eq];exact centered_sym_eq_shape nz bz _
 rw[hRhs]
 funext v
 apply propext
 change SymRegion (TransSet (neg x) (Body normal off)) (joinV 0 v)↔Shape nz bz (tailV x) v
 rw[centered_sym_eq_shape,shape_actual_symmetry,shape_actual_symmetry]
 have hAdd:add x (joinV 0 v)=joinV (x 0) (add (tailV x) v):=by
   apply vec_head_tail_ext
   · unfold add;rw[join_head,join_head];grind
   · funext i;unfold tailV add;rw[join_tail,join_tail]
 have hSub:sub x (joinV 0 v)=joinV (x 0) (sub (tailV x) v):=by
   apply vec_head_tail_ext
   · unfold sub;rw[join_head,join_head];grind
   · funext i;unfold tailV sub;rw[join_tail,join_tail]
 rw[hAdd,hSub]
 change Section (Body normal off) (x 0) (add (tailV x) v)∧Section (Body normal off) (x 0) (sub (tailV x) v)↔_
 rw[section_body_eq]
theorem cutoff_symmetry_propagates {A:Type}{d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(F:HorizontalVolume M N)(U:HorizontalUpperVolume M N)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))(R:K)(hR:0<R)(hBox:Box R (Body normal off))
 (x:V (K:=K) (d+1))(hx:Body normal off x):
 symmetricVolumeAt N (Body normal off) x≤4*R*power (2:K) d*symmetricVolumeAt M (Section (Body normal off) (x 0)) (tailV x):=by
 let A0:=Body normal off
 let S:=SymRegion (TransSet (neg x) A0)
 have hE:S=Shape normal off x:=centered_sym_eq_shape normal off x
 have hSv:N.valid S:=by rw[hE];exact shape_valid N _ _ _ hAv
 have hC:Convex S:=by rw[hE];exact R141CapNet.shape_convex _ _ _
 have hSy:Symmetric S:=by rw[hE];exact shape_symmetric _ _ _
 have hB:Box (2*R) S:=by
   intro y hy i
   obtain ⟨p,hp,he⟩:=hy.1
   have h1:=hBox p hp i
   have h2:=hBox x hx i
   have hEq:=congrArg (fun w:V (K:=K) (d+1)=>w i) he
   unfold add neg Bound at *
   grind
 have H:=central_section_lower M N F U S hSv hC hSy (2*R) (by grind) hB
 have hSec:Section S 0=SymRegion (TransSet (neg (tailV x)) (Section A0 (x 0))):=centered_sym_section_eq normal off x
 rw[hSec] at H
 change symmetricVolumeAt N A0 x≤_ at H
 change symmetricVolumeAt N A0 x≤4*R*power (2:K) d*symmetricVolumeAt M (Section A0 (x 0)) (tailV x)
 have hE2:2*(2*R)=4*R:=by grind
 rw[hE2] at H
 exact H
end R141CutoffSliceBoundedness
#print axioms R141CutoffSliceBoundedness.cutoff_symmetry_propagates

