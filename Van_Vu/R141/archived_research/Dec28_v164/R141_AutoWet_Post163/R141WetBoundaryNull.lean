import R141WetDivergence
namespace R141WetBoundaryNull
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement R141GeneralWeightedStep R141ActualIntervalBase R141IntervalBase R141WeightedRecursive R141CutoffMoments R141ActualCapMetadataV2 R141ActualFamilyMoments R141RobustHullCells R141CutoffSliceBoundedness R141ActiveCapNormalization R141ElementaryWetDivergence R141CapCutVolume R141WetSliceLower R141WetDivergence
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem intersection_valid {d:Nat}(M:AffineVolumeModel d K)(A B:V (K:=K) d→Prop)(hA:M.valid A)(hB:M.valid B):M.valid (fun x=>A x∧B x):=by
 have H:=M.diff_valid A (fun x=>A x∧¬B x) hA (M.diff_valid A B hA hB)
 have he:(fun x=>A x∧¬(A x∧¬B x))=(fun x=>A x∧B x):=by
   funext x;apply propext
   constructor
   · intro h;refine ⟨h.1,?_⟩;apply Classical.byContradiction;intro hn;exact h.2 ⟨h.1,hn⟩
   · intro h;exact ⟨h.1,fun hn=>hn.2 h.2⟩
 rwa[he] at H
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem symmetry_region_valid {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hA:M.valid A)(x:V (K:=K) d):
 M.valid (SymRegion (TransSet (neg x) A)):=intersection_valid M _ _ (M.trans_valid _ _ hA) (M.neg_valid _ (M.trans_valid _ _ hA))
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem symmetry_nonneg {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hA:M.valid A)(x:V (K:=K) d):
 0≤symmetricVolumeAt M A x:=M.nonneg _ (symmetry_region_valid M A hA x)
theorem contraction_symmetry_positive {d:Nat}(M:AffineVolumeModel d K)(L:LinearVolume M)(A:V (K:=K) d→Prop)
 (hA:M.valid A)(hConv:Convex A)(g:V (K:=K) d)(δ:K)(hδ:0<δ)(hBox:∀u,Cube δ u→A (add g u))
 (c:K)(hc:0≤c)(hc1:c<1)(y:V (K:=K) d)(hy:A y):
 0<symmetricVolumeAt M A (mix c y g):=by
 let x:=mix c y g
 let r:=(1-c)*δ
 have h1:0<1-c:=by grind
 have hr:0<r:=OrderedRing.mul_pos h1 hδ
 have hIn:∀u,Cube r u→A (add x u):=by
   intro u hu
   let v:=scale (1-c)⁻¹ u
   have hv:Cube δ v:=by
     intro i
     have h:=hu i
     have hI:0≤(1-c)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt h1)
     have hL:=OrderedRing.mul_le_mul_of_nonneg_left h.1 hI
     have hU:=OrderedRing.mul_le_mul_of_nonneg_left h.2 hI
     have hN:1-c≠0:=by grind
     have hE:(1-c)⁻¹*((1-c)*δ)=δ:=by rw[←Semiring.mul_assoc,Field.inv_mul_cancel hN,Semiring.one_mul]
     change (1-c)⁻¹*(-r)≤(1-c)⁻¹*u i at hL
     change (1-c)⁻¹*u i≤(1-c)⁻¹*r at hU
     unfold r at hL hU
     rw[Ring.mul_neg,hE] at hL
     rw[hE] at hU
     exact ⟨hL,hU⟩
   have H:=hConv y (add g v) c hc (Std.le_of_lt hc1) hy (hBox v hv)
   have he:mix c y (add g v)=add x u:=by
     funext i
     change c*y i+(1-c)*(g i+(1-c)⁻¹*u i)=(c*y i+(1-c)*g i)+u i
     have hN:1-c≠0:=by grind
     rw[Semiring.left_distrib,←Semiring.mul_assoc,Field.mul_inv_cancel hN,Semiring.one_mul]
     grind
   rwa[he] at H
 have hSub:∀u,Cube r u→SymRegion (TransSet (neg x) A) u:=by
   intro u hu
   have hNeg:Cube r (neg u):=by intro i;have h:=hu i;unfold Bound neg at *;grind
   constructor
   · exact ⟨add x u,hIn u hu,by funext i;unfold add neg;grind⟩
   · exact ⟨add x (neg u),hIn (neg u) hNeg,by funext i;unfold add neg;grind⟩
 have H:=M.mono _ _ (L.cube_valid r (Std.le_of_lt hr)) (symmetry_region_valid M A hA x) hSub
 rw[L.cube_volume r (Std.le_of_lt hr)] at H
 have h:=power_positive _ (OrderedRing.mul_pos (show 0<(2:K) by grind) hr) d
 exact Std.lt_of_lt_of_le h H
theorem power_bernoulli_lower (a:K)(ha:0≤a)(ha1:a≤1)(d:Nat):
 1-(d:K)*a≤power (1-a) d:=by
 induction d with
 |zero=>change (1:K)-(0:Nat)*a≤1;grind
 |succ d ih=>
   change 1-((d+1:Nat):K)*a≤(1-a)*power (1-a) d
   have hD:0≤(d:K):=nat_nonnegative d
   have H:=OrderedRing.mul_le_mul_of_nonneg_left ih (show 0≤1-a by grind)
   have hM:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hD ha) ha
   rw[Semiring.natCast_succ]
   grind
theorem zero_symmetry_volume {d:Nat}(M:AffineVolumeModel d K)(L:LinearVolume M)(A:V (K:=K) d→Prop)
 (hA:M.valid A)(hConv:Convex A)(hVol:M.vol A=1)(g:V (K:=K) d)(δ:K)(hδ:0<δ)(hBox:∀u,Cube δ u→A (add g u))
 (hZ:M.valid (symmetrySmall M A 0)):
 M.vol (symmetrySmall M A 0)=0:=by
 let Z:=symmetrySmall M A 0
 have hZ0:0≤M.vol Z:=M.nonneg _ hZ
 apply Classical.byContradiction
 intro hN
 have hz:0<M.vol Z:=by change M.vol Z≠0 at hN;grind
 let e:=M.vol Z/(2*((d:K)+1))
 have hd:0≤(d:K):=nat_nonnegative d
 have hDen:0<2*((d:K)+1):=by grind
 have hE:0<e:=by unfold e;rw[Field.div_eq_mul_inv];exact OrderedRing.mul_pos hz (Field.IsOrdered.inv_pos_iff.mpr hDen)
 have hZ1:M.vol Z≤1:=by
   have H:=M.mono Z A hZ hA (fun x hx=>hx.1)
   rwa[hVol] at H
 have hED:e*(2*((d:K)+1))=M.vol Z:=by
   unfold e
   rw[Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel (show 2*((d:K)+1)≠0 by grind),Semiring.mul_one]
 have he1:e<1:=by
   apply Classical.byContradiction
   intro h
   have H:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤e by grind) (Std.le_of_lt hDen)
   rw[Semiring.one_mul,hED] at H
   grind
 let c:=1-e
 let D:=TransSet (scale e g) (DilSet c A)
 have hc:0≤c:=by unfold c;grind
 have hc1:c<1:=by unfold c;grind
 have hDv:M.valid D:=M.trans_valid _ _ (M.dilate_valid _ _ hc hA)
 have hDvol:M.vol D=power c d:=by unfold D;rw[M.trans _ _ (M.dilate_valid _ _ hc hA),M.dilate _ _ hc hA,hVol,Semiring.mul_one]
 have hDsub:∀x,D x→A x∧¬Z x:=by
   intro x hx
   obtain ⟨p,⟨y,hy,hp⟩,hx⟩:=hx
   have hxe:x=mix c y g:=by rw[hx,hp];funext i;unfold mix add scale c;grind
   have h0:Cube δ (zeroV:V (K:=K) d):=by intro i;unfold zeroV Bound;grind
   have hg:=hBox zeroV h0
   have hgg:add g zeroV=g:=by funext i;unfold add zeroV;grind
   rw[hgg] at hg
   refine ⟨by rw[hxe];exact hConv _ _ _ hc (Std.le_of_lt hc1) hy hg,?_⟩
   intro hZx
   have hW:=contraction_symmetry_positive M L A hA hConv g δ hδ hBox c hc hc1 y hy
   rw[←hxe] at hW
   have H:=hZx.2
   grind
 have hDiff:=M.diff_valid A Z hA hZ
 have H:=M.mono D _ hDv hDiff hDsub
 rw[hDvol,M.diff A Z hA hZ (fun x hx=>hx.1),hVol] at H
 have H0:=power_bernoulli_lower e (Std.le_of_lt hE) (Std.le_of_lt he1) d
 change 1-(d:K)*e≤power c d at H0
 have heq:2*((d:K)+1)*e=M.vol Z:=by unfold e;rw[Field.div_eq_mul_inv];have h:=Field.mul_inv_cancel (show 2*((d:K)+1)≠0 by grind);grind
 have hM:=OrderedRing.mul_nonneg hd (Std.le_of_lt hE)
 grind
theorem actual_boundary_trim {d:Nat}(M:AffineVolumeModel d K)(L:LinearVolume M)(A:V (K:=K) d→Prop)
 (hA:M.valid A)(hConv:Convex A)(hVol:M.vol A=1)(g:V (K:=K) d)(δ:K)(hδ:0<δ)(hBox:∀u,Cube δ u→A (add g u))
 (hSym:∀s,M.valid (symmetrySmall M A s))(s:K)(hs:0<s):
 ∃B,M.valid B∧M.vol B=M.vol (symmetrySmall M A s)∧∀x,B x→symmetrySmall M A s x∧0<symmetricVolumeAt M A x:=by
 let Z:=symmetrySmall M A 0
 let E:=symmetrySmall M A s
 let B:=fun x=>E x∧¬Z x
 have hZ:=zero_symmetry_volume M L A hA hConv hVol g δ hδ hBox (hSym 0)
 have hZE:∀x,Z x→E x:=by intro x hx;exact ⟨hx.1,Std.le_trans hx.2 (Std.le_of_lt hs)⟩
 refine ⟨B,M.diff_valid _ _ (hSym s) (hSym 0),?_,?_⟩
 · unfold B
   rw[M.diff E Z (hSym s) (hSym 0) hZE]
   change M.vol E-M.vol Z=M.vol E
   rw[show M.vol Z=0 from hZ]
   grind
 · intro x hx
   refine ⟨hx.1,?_⟩
   apply Classical.byContradiction
   intro h
   exact hx.2 ⟨hx.1.1,by grind⟩

theorem body_interior_cube_from_cap_data {A:Type}{d:Nat}(M:AffineVolumeModel d K)
 (normal:A→V (K:=K) d)(off:A→K)(hVol:M.vol (Body normal off)=1)
 (hCent:∀u a,0<M.vol (Capped (Body normal off) u a)→Nonempty (VolumeCentroid M (Capped (Body normal off) u a)))
 (hSym:∀u a (D:VolumeCentroid M (Body (capNorm normal u) (capOff off a))),0<M.vol (Capped (Body normal off) u a)→Nonempty (SymmetricData M (capShape normal off u a (centroid D)))):
 ∃g:V (K:=K) d,∃δ:K,0<δ∧∀u,Cube δ u→Body normal off (add g u):=by
 let A0:=Body normal off
 let u:V (K:=K) d:=zeroV
 have hDot:∀x,dot u x=0:=by
   intro x;unfold dot u zeroV
   have he:(fun i=>0*x i)=(fun _=>0):=by funext i;grind
   rw[he,sum_zero]
 have hCap:Capped A0 u 0=A0:=by
   funext x;apply propext
   constructor
   · exact fun h=>h.1
   · exact fun h=>⟨h,by rw[hDot];exact Std.le_refl _⟩
 have hV:0<M.vol (Capped A0 u 0):=by rw[hCap];change 0<M.vol (Body normal off);rw[hVol];grind
 have hC:Nonempty (VolumeCentroid M (Body (capNorm normal u) (capOff off 0))):=by
   rw[body_cap_eq];exact hCent u 0 hV
 let D:=Classical.choice hC
 let S:=Classical.choice (hSym u 0 D hV)
 refine ⟨centroid D,S.delta,S.delta_pos,?_⟩
 intro y hy
 have hY:=S.box y hy
 have H:=((shape_actual_symmetry (capNorm normal u) (capOff off 0) (centroid D) y).mp hY).1
 exact fun a=>H (Sum.inl a)
theorem boundary_trim_from_cap_data {A:Type}{d:Nat}(M:AffineVolumeModel d K)(L:LinearVolume M)
 (normal:A→V (K:=K) d)(off:A→K)(hA:M.valid (Body normal off))(hVol:M.vol (Body normal off)=1)
 (hCent:∀u a,0<M.vol (Capped (Body normal off) u a)→Nonempty (VolumeCentroid M (Capped (Body normal off) u a)))
 (hSym:∀u a (D:VolumeCentroid M (Body (capNorm normal u) (capOff off a))),0<M.vol (Capped (Body normal off) u a)→Nonempty (SymmetricData M (capShape normal off u a (centroid D))))
 (hSymValid:∀s,M.valid (symmetrySmall M (Body normal off) s))(s:K)(hs:0<s):
 ∃B,M.valid B∧M.vol B=M.vol (symmetrySmall M (Body normal off) s)∧∀x,B x→symmetrySmall M (Body normal off) s x∧0<symmetricVolumeAt M (Body normal off) x:=by
 obtain ⟨g,δ,hδ,hBox⟩:=body_interior_cube_from_cap_data M normal off hVol hCent hSym
 exact actual_boundary_trim M L _ hA (body_convex normal off) hVol g δ hδ hBox hSymValid s hs
end R141WetBoundaryNull
#print axioms R141WetBoundaryNull.actual_boundary_trim
#print axioms R141WetBoundaryNull.boundary_trim_from_cap_data
