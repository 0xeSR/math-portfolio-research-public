import R141ActualIntervalBase
import R141ActualCapFamilies
namespace R141ActualWeightedGeometry
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem positive_volume_nonempty {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hA:M.valid A)(h:0<M.vol A):∃x,A x:=by
 apply Classical.byContradiction
 intro hn
 have he:(fun x=>A x∧¬A x)=A:=by funext x;apply propext;exact ⟨fun h=>h.1,fun hx=>False.elim (hn ⟨x,hx⟩)⟩
 have H:=M.diff A A hA hA (fun _ hx=>hx)
 rw[he] at H
 grind
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem join_head_tail {d:Nat}(x:V (K:=K) (d+1)):joinV (x 0) (tailV x)=x:=by
 apply vec_head_tail_ext
 · rfl
 · funext i;rfl
theorem actual_active_ambient_positive (sup:SupExists (K:=K)){A:Type}{d m:Nat}
 (M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(V0:HorizontalVolume M N)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (u:Fin m→V (K:=K) (d+1))(b:Fin m→K)(low high:Fin m→V (K:=K) (d+1))
 (hLow:∀l,Capped (Body normal off) (u l) (b l) (low l))(hHigh:∀l,Capped (Body normal off) (u l) (b l) (high l))
 (hCenter:∀z y,Section (Body normal off) z y→0<symmetricVolumeAt M (Section (Body normal off) z) y→Nonempty (CenteredSectionData M (Section (Body normal off) z) y))
 (x:V (K:=K) (d+1))(l:Fin m)
 (h:actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high x l):
 0<symmetricVolumeAt N (Body normal off) x:=by
 let z:=x 0
 let y:=tailV x
 let W:=high l 0-low l 0
 let a:=M.vol (Section (Capped (Body normal off) (u l) (b l)) z)
 let s:=a*W
 have hW:0<W:=by unfold W;have h1:=h.1;have h2:=h.2.1;grind
 have ha:0<a:=h.2.2.1
 have hs:0<s:=OrderedRing.mul_pos ha hW
 have hB:Section (Capped (Body normal off) (u l) (b l)) z y:=by unfold Section z y;rw[join_head_tail];exact h.2.2.2.1
 have hSym:0<symmetricVolumeAt M (Section (Body normal off) z) y:=h.2.2.2.2
 let D:=Classical.choice (hCenter z y hB.1 hSym)
 let i:=nearTag sup (d+1) (low l 0) (high l 0) z W
 have H:=actual_near_tag_bounds sup (d+1) (by omega) (low l 0) (high l 0) z W hW h.1 h.2.1 (Std.le_refl _)
 have hArea:a≤coarseScale (K:=K) (d+1) 0*s*W⁻¹:=by
   have hN:W≠0:=by grind
   have h0:coarseScale (K:=K) (d+1) 0=1:=by unfold coarseScale;rw[Nat.mul_zero];rfl
   rw[h0];unfold s
   have he:W*W⁻¹=1:=Field.mul_inv_cancel hN
   rw[Semiring.one_mul,Semiring.mul_assoc,he,Semiring.mul_one]
   exact Std.le_refl _
 have hPos:=actual_slice_point_lift_ratio sup M N V0 normal off hAv (u l) (b l) z y hB (low l) (high l) (hLow l) (hHigh l) s W hs hW i 0 H.1 H.2.1 ha hArea hSym D
 dsimp only at hPos
 have hp:=hPos.1
 unfold z y at hp
 rwa[join_head_tail] at hp
structure VerticalCapExtrema {A:Type}{d:Nat}(N:AffineVolumeModel (d+1) K)(normal:A→V (K:=K) (d+1))(off:A→K)
 (u:V (K:=K) (d+1))(b:K) where
 low:V (K:=K) (d+1)
 high:V (K:=K) (d+1)
 low_mem:Capped (Body normal off) u b low
 high_mem:Capped (Body normal off) u b high
 lower:∀x,Capped (Body normal off) u b x→low 0≤x 0
 upper:∀x,Capped (Body normal off) u b x→x 0≤high 0
 width_pos:0<high 0-low 0
theorem actual_cap_extrema (sup:SupExists (K:=K)){A:Type}{d:Nat}
 (N:AffineVolumeModel (d+1) K)(normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (R:K)(hR:0≤R)(hBox:Box R (Body normal off))
 (hFlat:∀B,N.valid B→(∃z,∀x,B x→x 0=z)→N.vol B=0)
 (u:V (K:=K) (d+1))(b:K)(hVol:0<N.vol (Capped (Body normal off) u b)):
 Nonempty (VerticalCapExtrema N normal off u b):=by
 let B:=Capped (Body normal off) u b
 let nb:=capNorm normal u
 let ob:=capOff off b
 have hB:B=Body nb ob:=body_cap_eq normal off u b |>.symm
 have hValid:N.valid B:=N.cap_valid _ hAv _ _
 obtain ⟨g,hg⟩:=positive_volume_nonempty N B hValid hVol
 have hg':Body nb ob g:=by rwa[←hB]
 have hBox':Box R (Body nb ob):=by rw[←hB];exact fun x hx=>hBox x hx.1
 obtain ⟨lo,hlo,hL⟩:=body_support_min sup nb ob g (unitV 0) R hR hBox' hg'
 obtain ⟨hi,hhi,hH⟩:=body_support_max sup nb ob g (unitV 0) R hR hBox' hg'
 have hLow:B lo:=by rwa[hB]
 have hHigh:B hi:=by rwa[hB]
 have hLower:∀x,B x→lo 0≤x 0:=by
   intro x hx
   have H:=hL x (by rwa[←hB])
   rwa[dot_head,dot_head] at H
 have hUpper:∀x,B x→x 0≤hi 0:=by
   intro x hx
   have H:=hH x (by rwa[←hB])
   rwa[dot_head,dot_head] at H
 have hW:0<hi 0-lo 0:=by
   apply Classical.byContradiction
   intro h
   have hLe:=hLower hi hHigh
   have hEq:hi 0=lo 0:=by grind
   have hZ:=hFlat B hValid ⟨lo 0,fun x hx=>by have h1:=hLower x hx;have h2:=hUpper x hx;grind⟩
   grind
 exact ⟨⟨lo,hi,hLow,hHigh,hLower,hUpper,hW⟩⟩
end R141ActualWeightedGeometry
#print axioms R141ActualWeightedGeometry.actual_active_ambient_positive
#print axioms R141ActualWeightedGeometry.actual_cap_extrema

