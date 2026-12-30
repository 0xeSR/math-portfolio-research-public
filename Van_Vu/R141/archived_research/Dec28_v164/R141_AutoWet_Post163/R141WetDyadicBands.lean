import R141WetSliceLower
namespace R141WetDyadicBands
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement R141GeneralWeightedStep R141ActualIntervalBase R141IntervalBase R141WeightedRecursive R141CutoffMoments R141ActualCapMetadataV2 R141ActualFamilyMoments R141RobustHullCells R141CutoffSliceBoundedness R141ActiveCapNormalization R141ElementaryWetDivergence R141CapCutVolume R141WetSliceLower
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
structure FarSection {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) (d+1)→Prop) where
 endpoint:V (K:=K) (d+1)
 end_mem:A endpoint
 sign:K
 sign_cases:sign=1∨sign= -1
 side:∀x,A x→0≤sign*(x 0-endpoint 0)
 z0:K
 dist_pos:0<sign*(z0-endpoint 0)
 area_pos:0<M.vol (Section A z0)
 mass_product:1/4≤sign*(z0-endpoint 0)*M.vol (Section A z0)
set_option maxHeartbeats 1500000 in
theorem actual_far_section (sup:SupExists (K:=K)){A:Type}{d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)
 (_F:HorizontalVolume M N)(U:HorizontalUpperVolume M N)(normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (R:K)(hR:0<R)(hBox:Box R (Body normal off))(hVol:N.vol (Body normal off)=1)
 (hFlat:∀B,N.valid B→(∃a,∀x,B x→x 0=a)→N.vol B=0):
 Nonempty (FarSection M (Body normal off)):=by
 let A0:=Body normal off
 have hP:0<N.vol A0:=by rw[hVol];grind
 obtain ⟨g,hg⟩:=positive_volume_nonempty N A0 hAv hP
 obtain ⟨lo,hlo,hL⟩:=body_support_min sup normal off g (unitV 0) R (Std.le_of_lt hR) hBox hg
 obtain ⟨hi,hhi,hH⟩:=body_support_max sup normal off g (unitV 0) R (Std.le_of_lt hR) hBox hg
 have hLow:∀x,A0 x→lo 0≤x 0:=by intro x hx;have H:=hL x hx;rwa[dot_head,dot_head] at H
 have hHigh:∀x,A0 x→x 0≤hi 0:=by intro x hx;have H:=hH x hx;rwa[dot_head,dot_head] at H
 let W:=hi 0-lo 0
 have hW0:0≤W:=by unfold W;have H:=hLow hi hhi;grind
 have hW:0<W:=by
   apply Classical.byContradiction
   intro h
   have hE:hi 0=lo 0:=by unfold W at *;grind
   have H:=hFlat A0 hAv ⟨lo 0,fun x hx=>by have h1:=hLow x hx;have h2:=hHigh x hx;grind⟩
   rw[hVol] at H
   grind
 let c:K:=(2*W)⁻¹
 have hc:0<c:=Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos (by grind) hW)
 have hSome:∃z:K,lo 0≤z∧z≤hi 0∧c≤M.vol (Section A0 z):=by
   apply Classical.byContradiction
   intro h
   have hU:∀z,lo 0≤z→z≤hi 0→M.vol (Section A0 z)≤c:=by
     intro z hz hz'
     apply Std.le_of_lt
     apply Classical.byContradiction
     intro hn
     exact h ⟨z,hz,hz',by grind⟩
   have H:=U.slice_upper A0 hAv (lo 0) (hi 0) c (hLow hi hhi) (Std.le_of_lt hc) (fun x hx=>⟨hLow x hx,hHigh x hx⟩) hU
   rw[hVol] at H
   change (1:K)≤W*c at H
   have hN:W≠0:=by grind
   have he:W*c=(2:K)⁻¹:=by unfold c;rw[Field.inv_mul];grind
   rw[he] at H
   grind
 obtain ⟨z,hzL,hzH,hA⟩:=hSome
 have hPos:0<M.vol (Section A0 z):=Std.lt_of_lt_of_le hc hA
 by_cases hFar:W/2≤z-lo 0
 · have hD:0<z-lo 0:=by grind
   have hM:=OrderedRing.mul_le_mul_of_nonneg_right hFar (Std.le_of_lt hc)
   have hM2:=OrderedRing.mul_le_mul_of_nonneg_left hA (Std.le_of_lt hD)
   have he:W/2*c=1/4:=by
     unfold c;rw[Field.inv_mul]
     have hn:W≠0:=by grind
     have hI:=Field.mul_inv_cancel hn
     grind
   rw[he] at hM
   exact ⟨⟨lo,hlo,1,Or.inl rfl,fun x hx=>by have h:=hLow x hx;grind,z,by grind,hPos,by grind⟩⟩
 · have hFar':W/2≤hi 0-z:=by unfold W at *;grind
   have hD:0<hi 0-z:=by grind
   have hM:=OrderedRing.mul_le_mul_of_nonneg_right hFar' (Std.le_of_lt hc)
   have hM2:=OrderedRing.mul_le_mul_of_nonneg_left hA (Std.le_of_lt hD)
   have he:W/2*c=1/4:=by
     unfold c;rw[Field.inv_mul]
     have hn:W≠0:=by grind
     have hI:=Field.mul_inv_cancel hn
     grind
   rw[he] at hM
   exact ⟨⟨hi,hhi,-1,Or.inr rfl,fun x hx=>by have h:=hHigh x hx;grind,z,by grind,hPos,by grind⟩⟩
noncomputable def bandHeight (H:K)(j:Nat):K:=H*power (4:K)⁻¹ j
theorem band_height_pos (H:K)(hH:0<H)(j:Nat):0<bandHeight H j:=OrderedRing.mul_pos hH (power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _)
theorem band_height_decreasing (H:K)(hH:0<H)(i j:Nat)(hij:i<j):bandHeight H j<bandHeight H i/2:=by
 have hP:=power_index_antitone ((4:K)⁻¹) (Field.IsOrdered.inv_pos_iff.mpr (by grind)) (by grind) (i+1) j (by omega)
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left hP (Std.le_of_lt hH)
 have hE:bandHeight H (i+1)=bandHeight H i/4:=by unfold bandHeight;change H*((4:K)⁻¹*power (4:K)⁻¹ i)=H*power (4:K)⁻¹ i/4;grind
 change bandHeight H j≤bandHeight H (i+1) at hM
 rw[hE] at hM
 have hP:=band_height_pos H hH i
 grind
theorem band_height_le (H:K)(hH:0<H)(j:Nat):bandHeight H j≤H:=by
 have hP:=power_index_antitone ((4:K)⁻¹) (Field.IsOrdered.inv_pos_iff.mpr (by grind)) (by grind) 0 j (by omega)
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left hP (Std.le_of_lt hH)
 change bandHeight H j≤H*1 at hM
 rwa[Semiring.mul_one] at hM
theorem band_area_budget (d J j:Nat)(hj:j<J)(H q s:K)(hH:0<H)(_hq:0<q)(_hs:0<s)(hHQ:1/4≤H*q)
 (hSmall:s≤(2:K)⁻¹*power (4:K)⁻¹ ((d+1)*J)):
 s≤2*power (2:K) d*bandHeight H j*(power (bandHeight H j/(2*H)) d*q):=by
 let v:=power (4:K)⁻¹ j
 have hv:0<v:=power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _
 have hN:H≠0:=by grind
 have he:bandHeight H j/(2*H)=v*(2:K)⁻¹:=by unfold bandHeight v;rw[Field.div_eq_mul_inv,Field.inv_mul];grind
 rw[he,power_product]
 have hP:0<power v d:=power_positive _ hv _
 have hP2:0<power (2:K) d:=power_positive _ (by grind) _
 have hP2N:power (2:K) d≠0:=by grind
 have hE:2*power (2:K) d*bandHeight H j*(power v d*power (2:K)⁻¹ d*q)=2*H*q*power v (d+1):=by
   rw[R141PositiveRoots.power_inverse (2:K) (by grind)]
   unfold bandHeight v
   change 2*power (2:K) d*(H*power (4:K)⁻¹ j)*(power (power (4:K)⁻¹ j) d*(power (2:K) d)⁻¹*q)=2*H*q*(power (4:K)⁻¹ j*power (power (4:K)⁻¹ j) d)
   grind
 rw[hE]
 have hQ:0<power v (d+1):=power_positive _ hv _
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right hHQ (Std.le_of_lt hQ)
 have hP0:=power_index_antitone ((4:K)⁻¹) (Field.IsOrdered.inv_pos_iff.mpr (by grind)) (by grind) ((d+1)*j) ((d+1)*J) (Nat.mul_le_mul_left _ (by omega))
 have hE2:power v (d+1)=power (4:K)⁻¹ ((d+1)*j):=by unfold v;rw[power_iterate];rw[Nat.mul_comm]
 rw[←hE2] at hP0
 have hM2:=OrderedRing.mul_le_mul_of_nonneg_left hP0 (show 0≤(2:K)⁻¹ by grind)
 grind
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem disjoint_list_of_pairwise {I X:Type}(D:I→X→Prop)(l:List I)(hN:l.Nodup)(hD:∀i j x,i≠j→D i x→¬D j x):DisjointList D l:=by
 induction l with
 |nil=>exact trivial
 |cons i l ih=>
   have h:=List.nodup_cons.mp hN
   refine ⟨?_,ih h.2⟩
   intro x hx hh
   obtain ⟨j,hj,hxj⟩:=(unionList_mem D l x).mp hh
   have hij:i≠j:=fun e=>h.1 (e.symm ▸ hj)
   exact hD i j x hij hx hxj
def bandSlab {d:Nat}(M:AffineVolumeModel (d+1) K)(A:V (K:=K) (d+1)→Prop)(s sg a H:K)(j:Nat)(x:V (K:=K) (d+1)):Prop:=
 symmetrySmall M A s x∧bandHeight H j/2≤sg*(x 0-a)∧sg*(x 0-a)≤bandHeight H j
theorem band_valid {d:Nat}(M:AffineVolumeModel (d+1) K)(A:V (K:=K) (d+1)→Prop)(s sg a H:K)(j:Nat)(hA:M.valid (symmetrySmall M A s)):
 M.valid (bandSlab M A s sg a H j):=by
 let B:=symmetrySmall M A s
 let u:V (K:=K) (d+1):=scale sg (unitV 0)
 let D:=Capped (Capped B u (bandHeight H j+sg*a)) (neg u) (-(bandHeight H j/2+sg*a))
 have hD:M.valid D:=M.cap_valid _ (M.cap_valid _ hA _ _) _ _
 have he:bandSlab M A s sg a H j=D:=by
   funext x;apply propext
   have he:dot u x=sg*x 0:=by unfold u;rw[dot_comm,dot_scale,dot_unit]
   have he':dot (neg u) x= -(sg*x 0):=by rw[dot_comm,dot_neg,dot_comm,he]
   unfold bandSlab D Capped
   rw[he,he']
   change (B x∧_∧_)↔(B x∧_)∧_
   grind
 rwa[←he] at hD
theorem band_disjoint {d:Nat}(M:AffineVolumeModel (d+1) K)(A:V (K:=K) (d+1)→Prop)(s sg a H:K)(hH:0<H)
 (i j:Nat)(hij:i≠j)(x:V (K:=K) (d+1))(hi:bandSlab M A s sg a H i x):
 ¬bandSlab M A s sg a H j x:=by
 intro hj
 by_cases h:i<j
 · have hL:=band_height_decreasing H hH i j h
   have h1:=hi.2.1
   have h2:=hj.2.2
   grind
 · have hL:=band_height_decreasing H hH j i (by omega)
   have h1:=hj.2.1
   have h2:=hi.2.2
   grind
theorem band_energy_arithmetic (d:Nat)(s H:K)(hH:0<H)(_hs:0<s):
 H/2*(s*(2*power (2:K) d*H)⁻¹*(power (2:K) d)⁻¹)=s*(4*power (2:K) d*power (2:K) d)⁻¹:=by
 have hP:0<power (2:K) d:=power_positive _ (by grind) _
 have hHN:H≠0:=by grind
 have hPN:power (2:K) d≠0:=by grind
 simp only[Field.inv_mul,Field.div_eq_mul_inv]
 grind
set_option maxHeartbeats 4000000 in
theorem actual_symmetry_dyadic_lower (sup:SupExists (K:=K)){A:Type}{d:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(F:HorizontalVolume M N)(U:HorizontalUpperVolume M N)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (R C:K)(hR:0<R)(hC:0≤C)(hBox:Box R (Body normal off))(hVol:N.vol (Body normal off)=1)
 (Fslice:SliceVolumeModel d K R C)(MFslice:SliceAgreement M R C Fslice)
 (hFlat:∀B,N.valid B→(∃a,∀x,B x→x 0=a)→N.vol B=0)
 (s:K)(hs:0<s)(J:Nat)(hSmall:s≤(2:K)⁻¹*power (4:K)⁻¹ ((d+1)*J))
 (hSym:N.valid (symmetrySmall N (Body normal off) s))
 (hSliceSym:∀z t,M.valid (symmetrySmall M (Section (Body normal off) z) t)):
 (J:K)*s*(4*power (2:K) d*power (2:K) d)⁻¹≤N.vol (symmetrySmall N (Body normal off) s):=by
 let A0:=Body normal off
 let E:=symmetrySmall N A0 s
 let D:=Classical.choice (actual_far_section sup M N F U normal off hAv R hR hBox hVol hFlat)
 let p:=D.endpoint
 let sg:=D.sign
 let z0:=D.z0
 let H:=sg*(z0-p 0)
 let q:=M.vol (Section A0 z0)
 have hH:0<H:=D.dist_pos
 have hq:0<q:=D.area_pos
 have hHQ:1/4≤H*q:=D.mass_product
 have hSide:∀x,A0 x→0≤sg*(x 0-p 0):=D.side
 let height:=fun j:Fin J=>bandHeight H j.val
 let δ:=fun j:Fin J=>s*(2*power (2:K) d*height j)⁻¹
 let B:=fun j:Fin J=>bandSlab N A0 s sg (p 0) H j.val
 have hh:∀j,0<height j:=fun j=>band_height_pos H hH j.val
 have hPow:0<power (2:K) d:=power_positive _ (by grind) _
 have hδ:∀j,0<δ j:=fun j=>OrderedRing.mul_pos hs (Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) hPow) (hh j)))
 have hArea:∀j z,height j/2≤sg*(z-p 0)→sg*(z-p 0)≤height j→δ j≤M.vol (Section A0 z):=by
   intro j z hLo hHi
   let h:=sg*(z-p 0)
   let c:=h*H⁻¹
   have hHp:0<height j:=hh j
   have hHi':h≤H:=Std.le_trans hHi (band_height_le H hH j.val)
   have h0:0<h:=by change height j/2≤h at hLo;grind
   have hInv:0<H⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hH
   have hc:0<c:=OrderedRing.mul_pos h0 hInv
   have hc1:c≤1:=by
     have H0:=OrderedRing.mul_le_mul_of_nonneg_right hHi' (Std.le_of_lt hInv)
     unfold c
     have hN:H≠0:=by grind
     rwa[Field.mul_inv_cancel hN] at H0
   have hC0:height j/(2*H)≤c:=by
     have hM:=OrderedRing.mul_le_mul_of_nonneg_right hLo (Std.le_of_lt hInv)
     change height j/2*H⁻¹≤c at hM
     have hE:height j/2*H⁻¹=height j/(2*H):=by rw[Field.div_eq_mul_inv,Field.div_eq_mul_inv,Field.inv_mul];grind
     rwa[hE] at hM
   have hEq:(1-c)*p 0+c*z0=z:=by
     have hN:H≠0:=by grind
     unfold c h H
     rcases D.sign_cases with hs0|hs0
     · change sg=1 at hs0
       rw[hs0]
       have hN':z0-p 0≠0:=by unfold H at hN;rw[hs0] at hN;grind
       grind
     · change sg= -1 at hs0
       rw[hs0]
       have hN':z0-p 0≠0:=by unfold H at hN;rw[hs0] at hN;grind
       grind
   have hS:=interpolated_section_scaled_lower M N F A0 hAv (body_convex _ _) z0 p D.end_mem c (Std.le_of_lt hc) hc1
   rw[hEq] at hS
   have hA0:0≤height j/(2*H):=by rw[Field.div_eq_mul_inv];exact OrderedRing.mul_nonneg (Std.le_of_lt hHp) (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt (OrderedRing.mul_pos (by grind) hH)))
   have hPowBound:=power_monotone (height j/(2*H)) c hA0 hC0 d
   have hA1:=OrderedRing.mul_le_mul_of_nonneg_right hPowBound (Std.le_of_lt hq)
   have hArea:=Std.le_trans hA1 hS
   have hBudget:=band_area_budget d J j.val j.isLt H q s hH hq hs hHQ hSmall
   change s≤2*power (2:K) d*height j*(power (height j/(2*H)) d*q) at hBudget
   have hPos:0<2*power (2:K) d*height j:=OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) hPow) hHp
   have hScale:=OrderedRing.mul_le_mul_of_nonneg_left hArea (Std.le_of_lt hPos)
   have hL:=Std.le_trans hBudget hScale
   have hI:0<(2*power (2:K) d*height j)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hPos
   have hMul:=OrderedRing.mul_le_mul_of_nonneg_right hL (Std.le_of_lt hI)
   have hN:2*power (2:K) d*height j≠0:=by grind
   have he:(2*power (2:K) d*height j*M.vol (Section A0 z))*(2*power (2:K) d*height j)⁻¹=M.vol (Section A0 z):=by have hI:=Field.mul_inv_cancel hN;grind
   rw[he] at hMul
   exact hMul
 have hSlice:∀j z,height j/2≤sg*(z-p 0)→sg*(z-p 0)≤height j→δ j*(power (2:K) d)⁻¹≤M.vol (Section (B j) z):=by
   intro j z hLo hHi
   let Q:=Section A0 z
   let nz:=fun a=>tailV (normal a)
   let bz:=fun a=>off a+normal a 0*z
   have he:Q=Body nz bz:=section_body_eq normal off z
   have hQv:M.valid Q:=F.section_valid _ hAv z
   have hV:M.valid (Body nz bz):=by rwa[←he]
   have hBoxQ:Box R (Body nz bz):=by
     rw[←he]
     intro y hy i
     have h:=hBox (joinV z y) hy i.succ
     exact h
   have hAreaQ:δ j≤M.vol (Body nz bz):=by rw[←he];exact hArea j z hLo hHi
   have hSymQ:M.valid (symmetrySmall M (Body nz bz) (δ j)):=by rw[←he];exact hSliceSym z (δ j)
   have H0:=symmetry_small_linear_lower sup hd M nz bz hV R C (Std.le_of_lt hR) hC hBoxQ Fslice MFslice (δ j) (hδ j) hAreaQ hSymQ
   rw[←he] at H0
   have hInside:∀y,symmetrySmall M Q (δ j) y→Section (B j) z y:=by
     intro y hy
     have hX:A0 (joinV z y):=hy.1
     have hW:=symmetry_height_upper M N F U normal off hAv (joinV z y) hX sg (p 0) D.sign_cases hSide
     have hTail:tailV (joinV z y)=y:=by funext i;rfl
     rw[join_head,hTail] at hW
     have hP:0≤sg*(z-p 0):=by have h:=hh j;grind
     have hF:0≤2*sg*(z-p 0)*power (2:K) d:=by
       have H0:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤(2:K) by grind) hP) (Std.le_of_lt hPow)
       grind
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left hy.2 hF
     have h2:=OrderedRing.mul_le_mul_of_nonneg_right hHi (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤(2:K) by grind) (Std.le_of_lt hPow)) (Std.le_of_lt (hδ j)))
     have hEq:2*power (2:K) d*height j*δ j=s:=by
       unfold δ
       have hP:0<2*power (2:K) d*height j:=OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) hPow) (hh j)
       have hN:2*power (2:K) d*height j≠0:=by grind
       have he:=Field.mul_inv_cancel hN
       grind
     have hB: symmetricVolumeAt N A0 (joinV z y)≤s:=by
       have H:=Std.le_trans hW h1
       have h2':2*sg*(z-p 0)*power (2:K) d*δ j≤2*power (2:K) d*height j*δ j:=by grind
       rw[hEq] at h2'
       exact Std.le_trans H h2'
     exact ⟨⟨hX,hB⟩,hLo,hHi⟩
   have hBandV:N.valid (B j):=band_valid N A0 s sg (p 0) H j.val hSym
   have hQ:=M.mono _ _ (hSliceSym z (δ j)) (F.section_valid _ hBandV z) hInside
   exact Std.le_trans H0 hQ
 have hBv:∀j,N.valid (B j):=fun j=>band_valid N A0 s sg (p 0) H j.val hSym
 have hMass:∀j,s*(4*power (2:K) d*power (2:K) d)⁻¹≤N.vol (B j):=by
   intro j
   let c:=δ j*(power (2:K) d)⁻¹
   have hc:0≤c:=OrderedRing.mul_nonneg (Std.le_of_lt (hδ j)) (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hPow))
   have hHp:0<height j:=hh j
   have hE:height j/2*c=s*(4*power (2:K) d*power (2:K) d)⁻¹:=band_energy_arithmetic d s (height j) hHp hs
   rcases D.sign_cases with hs0|hs0
   · change sg=1 at hs0
     have hS:∀z,p 0+height j/2≤z→z≤p 0+height j→c≤M.vol (Section (B j) z):=by
       intro z hL hU
       exact hSlice j z (by rw[hs0];grind) (by rw[hs0];grind)
     have hLower:=F.slice_lower (B j) (hBv j) (p 0+height j/2) (p 0+height j) c (by grind) hc hS
     have he:p 0+height j-(p 0+height j/2)=height j/2:=by grind
     rw[he,hE] at hLower
     exact hLower
   · change sg= -1 at hs0
     have hS:∀z,p 0-height j≤z→z≤p 0-height j/2→c≤M.vol (Section (B j) z):=by
       intro z hL hU
       exact hSlice j z (by rw[hs0];grind) (by rw[hs0];grind)
     have hLower:=F.slice_lower (B j) (hBv j) (p 0-height j) (p 0-height j/2) c (by grind) hc hS
     have he:p 0-height j/2-(p 0-height j)=height j/2:=by grind
     rw[he,hE] at hLower
     exact hLower
 let l:=List.ofFn (fun j:Fin J=>j)
 have hDis:DisjointList B l:=disjoint_list_of_pairwise B l (fin_list_nodup J) (fun i j x hij hx=>band_disjoint N A0 s sg (p 0) H hH i.val j.val (fun h=>hij (Fin.ext h)) x hx)
 obtain ⟨hU,hLower⟩:=unionList_volume_lower N E hSym B hBv (s*(4*power (2:K) d*power (2:K) d)⁻¹) hMass l hDis
 have hSub:∀x,unionList B l x→E x:=by
   intro x hx
   obtain ⟨j,hj,hB⟩:=(unionList_mem B l x).mp hx
   exact hB.1
 have hM:=N.mono _ _ hU hSym hSub
 have hl:l.length=J:=by unfold l;rw[List.length_ofFn]
 rw[hl] at hLower
 have H0:=Std.le_trans hLower hM
 grind
end R141WetDyadicBands
#print axioms R141WetDyadicBands.actual_symmetry_dyadic_lower
