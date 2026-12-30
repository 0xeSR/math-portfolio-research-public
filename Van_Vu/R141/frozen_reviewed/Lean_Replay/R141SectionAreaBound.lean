import R141ActualSliceCertificate
namespace R141SectionAreaBound
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem section_interpolated_lower {d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(V0:HorizontalVolume M N)
 (A:V (K:=K) (d+1)→Prop)(hA:N.valid A)(hC:Convex A)(z:K)(p:V (K:=K) (d+1))(hp:A p)(c:K)(hc:0≤c)(hc1:c≤(2:K)⁻¹):
 power (2:K)⁻¹ d*M.vol (Section A z)≤M.vol (Section A (c*p 0+(1-c)*z)):=by
 let B:=Section A z
 let T:=TransSet (scale c (tailV p)) (DilSet (1-c) B)
 have hB:M.valid B:=V0.section_valid _ hA z
 have h1:0≤1-c:=by grind
 have hD:=M.dilate_valid (1-c) B h1 hB
 have hT:M.valid T:=M.trans_valid _ _ hD
 have hSub:∀x,T x→Section A (c*p 0+(1-c)*z) x:=by
   intro x hx
   obtain ⟨v,⟨y,hy,rfl⟩,rfl⟩:=hx
   have h:=hC p (joinV z y) c hc (by grind) hp hy
   have e:mix c p (joinV z y)=joinV (c*p 0+(1-c)*z) (add (scale c (tailV p)) (scale (1-c) y)):=by
     apply vec_head_tail_ext
     · unfold mix;rw[join_head,join_head]
     · funext i;unfold tailV mix add scale;rw[join_tail,join_tail]
   rw[e] at h
   exact h
 have h:=M.mono T _ hT (V0.section_valid _ hA _) hSub
 unfold T at h
 rw[M.trans _ _ hD,M.dilate _ _ h1 hB] at h
 have hPow:=power_monotone ((2:K)⁻¹) (1-c) (by grind) (by grind) d
 exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right hPow (M.nonneg _ hB)) h
theorem section_area_right {d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(V0:HorizontalVolume M N)
 (A:V (K:=K) (d+1)→Prop)(hA:N.valid A)(hC:Convex A)(z:K)(p:V (K:=K) (d+1))(hp:A p)(h: z<p 0):
 (p 0-z)/2*power (2:K)⁻¹ d*M.vol (Section A z)≤N.vol A:=by
 let W:=p 0-z
 have hW:0<W:=by unfold W;grind
 have hWi:0<W⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hW
 have hNe:W≠0:=by grind
 let q:=power (2:K)⁻¹ d*M.vol (Section A z)
 have hq:0≤q:=OrderedRing.mul_nonneg (Std.le_of_lt (power_positive _ (by grind) _)) (M.nonneg _ (V0.section_valid _ hA _))
 have hS:∀t,z≤t→t≤z+W/2→q≤M.vol (Section A t):=by
   intro t ht hT
   let c:=(t-z)*W⁻¹
   have hc:0≤c:=OrderedRing.mul_nonneg (by grind) (by grind)
   have hc1:c≤(2:K)⁻¹:=by
     have h0: t-z≤W/2:=by grind
     have h1:=OrderedRing.mul_le_mul_of_nonneg_right h0 (show 0≤W⁻¹ by grind)
     unfold c;grind
   have he:c*p 0+(1-c)*z=t:=by unfold c;change (t-z)*W⁻¹*p 0+(1-(t-z)*W⁻¹)*z=t;have h0:W=p 0-z:=rfl;grind
   have H:=section_interpolated_lower M N V0 A hA hC z p hp c hc hc1
   rwa[he] at H
 have hMain:=V0.slice_lower A hA z (z+W/2) q (by grind) hq hS
 unfold q W at hMain
 grind
theorem section_area_left {d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(V0:HorizontalVolume M N)
 (A:V (K:=K) (d+1)→Prop)(hA:N.valid A)(hC:Convex A)(z:K)(p:V (K:=K) (d+1))(hp:A p)(h:p 0<z):
 (z-p 0)/2*power (2:K)⁻¹ d*M.vol (Section A z)≤N.vol A:=by
 let W:=z-p 0
 have hW:0<W:=by unfold W;grind
 have hWi:0<W⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hW
 have hNe:W≠0:=by grind
 let q:=power (2:K)⁻¹ d*M.vol (Section A z)
 have hq:0≤q:=OrderedRing.mul_nonneg (Std.le_of_lt (power_positive _ (by grind) _)) (M.nonneg _ (V0.section_valid _ hA _))
 have hS:∀t,z-W/2≤t→t≤z→q≤M.vol (Section A t):=by
   intro t ht hT
   let c:=(z-t)*W⁻¹
   have hc:0≤c:=OrderedRing.mul_nonneg (by grind) (by grind)
   have hc1:c≤(2:K)⁻¹:=by
     have h0:z-t≤W/2:=by grind
     have h1:=OrderedRing.mul_le_mul_of_nonneg_right h0 (show 0≤W⁻¹ by grind)
     unfold c;grind
   have he:c*p 0+(1-c)*z=t:=by unfold c;have h0:W=z-p 0:=rfl;grind
   have H:=section_interpolated_lower M N V0 A hA hC z p hp c hc hc1
   rwa[he] at H
 have hMain:=V0.slice_lower A hA (z-W/2) z q (by grind) hq hS
 unfold q W at hMain
 grind
theorem cap_width_section_bound {d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(V0:HorizontalVolume M N)
 (A:V (K:=K) (d+1)→Prop)(hA:N.valid A)(hC:Convex A)(z:K)(p q:V (K:=K) (d+1))(hp:A p)(hq:A q)
 (W:K)(hW:0<W)(hWidth:W≤q 0-p 0)(s:K)(hS:N.vol A≤power (2:K)⁻¹ d*(s/4)):
 M.vol (Section A z)≤s*W⁻¹:=by
 have hFar:(W/2≤q 0-z)∨(W/2≤z-p 0):=by grind
 let k:=power (2:K)⁻¹ d
 have hk:0<k:=power_positive _ (by grind) _
 have hB:0≤M.vol (Section A z):=M.nonneg _ (V0.section_valid _ hA _)
 have hT:W/4*k*M.vol (Section A z)≤N.vol A:=by
   rcases hFar with h|h
   · have H:=section_area_right M N V0 A hA hC z q hq (by grind)
     have hM:=OrderedRing.mul_le_mul_of_nonneg_right (show W/4≤(q 0-z)/2 by grind) (OrderedRing.mul_nonneg (show 0≤k by grind) hB)
     exact Std.le_trans (by grind) H
   · have H:=section_area_left M N V0 A hA hC z p hp (by grind)
     have hM:=OrderedRing.mul_le_mul_of_nonneg_right (show W/4≤(z-p 0)/2 by grind) (OrderedRing.mul_nonneg (show 0≤k by grind) hB)
     exact Std.le_trans (by grind) H
 have H:=Std.le_trans hT hS
 have hX:0<W/4*k:=OrderedRing.mul_pos (by grind) hk
 have hXi:0<(W/4*k)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hX
 have H2:=OrderedRing.mul_le_mul_of_nonneg_left H (show 0≤(W/4*k)⁻¹ by grind)
 have e:(W/4*k)⁻¹*(k*(s/4))=s*W⁻¹:=by grind
 have ee:(W/4*k)⁻¹*(W/4*k*M.vol (Section A z))=M.vol (Section A z):=by
   have hN:W/4*k≠0:=by exact fun h=>Std.lt_irrefl (h ▸ hX : (0:K)<0)
   have hI:(W/4*k)⁻¹*(W/4*k)=1:=by grind
   rw[←Semiring.mul_assoc,hI,Semiring.one_mul]
 rw[e,ee] at H2
 exact H2
end R141SectionAreaBound
#print axioms R141SectionAreaBound.section_interpolated_lower
#print axioms R141SectionAreaBound.cap_width_section_bound

