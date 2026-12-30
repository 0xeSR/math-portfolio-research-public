import R141ElementaryWetDivergence
namespace R141WetSliceLower
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement R141GeneralWeightedStep R141ActualIntervalBase R141IntervalBase R141WeightedRecursive R141CutoffMoments R141ActualCapMetadataV2 R141ActualFamilyMoments R141RobustHullCells R141CutoffSliceBoundedness R141ActiveCapNormalization R141ElementaryWetDivergence R141CapCutVolume
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def symmetrySmall {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(s:K)(x:V (K:=K) d):Prop:=
 A x∧symmetricVolumeAt M A x≤s
theorem interpolated_section_scaled_lower {d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(F:HorizontalVolume M N)
 (A:V (K:=K) (d+1)→Prop)(hA:N.valid A)(hC:Convex A)(z:K)(p:V (K:=K) (d+1))(hp:A p)(c:K)(hc:0≤c)(hc1:c≤1):
 power c d*M.vol (Section A z)≤M.vol (Section A ((1-c)*p 0+c*z)):=by
 let B:=Section A z
 let T:=TransSet (scale (1-c) (tailV p)) (DilSet c B)
 have hB:M.valid B:=F.section_valid _ hA z
 have hD:=M.dilate_valid c B hc hB
 have hT:M.valid T:=M.trans_valid _ _ hD
 have hSub:∀x,T x→Section A ((1-c)*p 0+c*z) x:=by
   intro x hx
   obtain ⟨v,⟨y,hy,rfl⟩,rfl⟩:=hx
   have h:=hC p (joinV z y) (1-c) (by grind) (by grind) hp hy
   have e:mix (1-c) p (joinV z y)=joinV ((1-c)*p 0+c*z) (add (scale (1-c) (tailV p)) (scale c y)):=by
     apply vec_head_tail_ext
     · unfold mix;rw[join_head,join_head];grind
     · funext i;unfold tailV mix add scale;rw[join_tail,join_tail];grind
   rw[e] at h
   exact h
 have h:=M.mono T _ hT (F.section_valid _ hA _) hSub
 unfold T at h
 rw[M.trans _ _ hD,M.dilate _ _ hc hB] at h
 exact h
theorem symmetry_height_upper {A:Type}{d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(F:HorizontalVolume M N)(U:HorizontalUpperVolume M N)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (x:V (K:=K) (d+1))(hx:Body normal off x)(sg a:K)(hsg:sg=1∨sg= -1)
 (hSide:∀y,Body normal off y→0≤sg*(y 0-a)):
 symmetricVolumeAt N (Body normal off) x≤2*sg*(x 0-a)*power (2:K) d*symmetricVolumeAt M (Section (Body normal off) (x 0)) (tailV x):=by
 let A0:=Body normal off
 let S:=SymRegion (TransSet (neg x) A0)
 let h:=sg*(x 0-a)
 have h0:0≤h:=hSide x hx
 have hE:S=Shape normal off x:=centered_sym_eq_shape normal off x
 have hSv:N.valid S:=by rw[hE];exact shape_valid N _ _ _ hAv
 have hC:Convex S:=by rw[hE];exact R141CapNet.shape_convex _ _ _
 have hSy:Symmetric S:=by rw[hE];exact shape_symmetric _ _ _
 have hSupport:∀y,S y→-h≤y 0∧y 0≤h:=by
   intro y hy
   obtain ⟨p,hp,he⟩:=hy.1
   obtain ⟨q,hq,he'⟩:=hy.2
   have h1:=hSide p hp
   have h2:=hSide q hq
   have hE1:=congrArg (fun v:V (K:=K) (d+1)=>v 0) he
   have hE2:=congrArg (fun v:V (K:=K) (d+1)=>v 0) he'
   unfold add neg at hE1 hE2
   unfold h
   rcases hsg with hSg|hSg
   · rw[hSg] at h1 h2 ⊢;grind
   · rw[hSg] at h1 h2 ⊢;grind
 let c:=power (2:K) d*M.vol (Section S 0)
 have hc:0≤c:=OrderedRing.mul_nonneg (Std.le_of_lt (power_positive _ (by grind) _)) (M.nonneg _ (F.section_valid _ hSv _))
 have H:=U.slice_upper S hSv (-h) h c (by grind) hc hSupport (fun z _ _=>symmetric_slice_area_bound M N F S hSv hC hSy z)
 have hSec:Section S 0=SymRegion (TransSet (neg (tailV x)) (Section A0 (x 0))):=centered_sym_section_eq normal off x
 unfold c at H
 rw[hSec] at H
 change symmetricVolumeAt N A0 x≤(h- -h)*(power (2:K) d*symmetricVolumeAt M (Section A0 (x 0)) (tailV x)) at H
 change symmetricVolumeAt N A0 x≤2*sg*(x 0-a)*power (2:K) d*symmetricVolumeAt M (Section A0 (x 0)) (tailV x)
 unfold h at H
 grind
set_option maxHeartbeats 1500000 in
theorem symmetry_small_linear_lower (sup:SupExists (K:=K)){A:Type}{d:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(normal:A→V (K:=K) d)(off:A→K)(hAv:M.valid (Body normal off))
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R (Body normal off))(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (s:K)(hs:0<s)(hsA:s≤M.vol (Body normal off))(hWet:M.valid (symmetrySmall M (Body normal off) s)):
 s*(power (2:K) d)⁻¹≤M.vol (symmetrySmall M (Body normal off) s):=by
 let A0:=Body normal off
 let t:=s*(power (2:K) d)⁻¹
 have hP:0<power (2:K) d:=power_positive _ (by grind) _
 have hP1:1≤power (2:K) d:=by
   have H:=power_monotone (1:K) 2 (by grind) (by grind) d
   rw[R141PoissonAnalytic.power_one] at H
   exact H
 have ht:0<t:=OrderedRing.mul_pos hs (Field.IsOrdered.inv_pos_iff.mpr hP)
 have htA:t≤M.vol A0:=by
   have H:=inverse_order (1:K) (power (2:K) d) (by grind) hP1
   have H2:=OrderedRing.mul_le_mul_of_nonneg_left H (Std.le_of_lt hs)
   unfold t
   exact Std.le_trans (by grind) hsA
 obtain ⟨g,hg⟩:=positive_volume_nonempty M A0 hAv (Std.lt_of_lt_of_le hs hsA)
 let i:Fin d:=⟨0,hd⟩
 let u:=unitV (K:=K) i
 obtain ⟨p,hp,hMax⟩:=body_support_max sup normal off g u R hR hBox hg
 have hEq:Capped A0 u (dot u p)=A0:=by funext x;apply propext;exact ⟨fun h=>h.1,fun h=>⟨h,hMax x h⟩⟩
 have hu:u i≠0:=by unfold u unitV;rw[if_pos rfl];grind
 obtain ⟨b,hb,hVol⟩:=cap_resize_down sup M A0 hAv (body_convex normal off) R C hR hC hBox F MF u i hu (dot u p) t ht (by rw[hEq];exact htA)
 obtain ⟨q,hq,hMin⟩:=body_support_min sup normal off g u R hR hBox hg
 have hSub:∀x,Capped A0 u b x→symmetrySmall M A0 s x:=by
   intro x hx
   have H:=cap_symmetric_volume_upper M normal off hAv u q x b hq hMin hx
   rw[hVol] at H
   refine ⟨hx.1,?_⟩
   have he:power (2:K) d*t=s:=by
     unfold t
     have hN:power (2:K) d≠0:=by grind
     have hInv:=Field.mul_inv_cancel hN
     grind
   rwa[he] at H
 have H:=M.mono _ _ (M.cap_valid A0 hAv u b) hWet hSub
 rw[hVol] at H
 exact H
end R141WetSliceLower
#print axioms R141WetSliceLower.symmetry_height_upper
#print axioms R141WetSliceLower.symmetry_small_linear_lower
