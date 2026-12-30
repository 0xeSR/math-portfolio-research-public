import scripts.DefectActualOrdinaryRejection
/-! Sharp capped own-mate second moment on the actual finite graph.
Only graph source failure, known local geometric loss and the true
one-sided boundary flux occur; no acceptance or inverse assumption. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualOrdinaryHYGeometry Vu.DefectActualOrdinaryRejection
  Vu.DefectActualBicyclicFlux Vu.DefectActualRegularSwitchLaw Vu.DefectActualDeletedPairComparison
  Vu.DefectActualCappedEdgeMoment Vu.DefectActualTwoSidedStarBudget Vu.DefectActualCommonStarScale
  Vu.DefectActualLocalStarScale Vu.DefectActualLiteralSourceCaps Vu.DefectActualSourceRescaling
  Vu.DefectActualTreeCavityNormalization Vu.DefectActualHYMarkedDeletion Vu.DefectActualOldMarkedCavity
  Vu.DefectActualGlobalHYCap Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualOwnCavityLaw
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem combine (x s t s₀ t₀:ℝ) (w:x≤64*(33:ℝ)^4*s+1024*t) (a:s≤s₀) (b:t≤t₀):x≤64*(33:ℝ)^4*s₀+1024*t₀:=by linarith
theorem canon {α:Type*} (p:Prop) (dc:Decidable p) (a b:α):@ite α p dc a b=@ite α p (Classical.propDecidable p) a b:=by
  by_cases h:p
  · simp only [if_pos h]
  · simp only [if_neg h]
set_option maxHeartbeats 800000 in
theorem actual (R l:ℕ) (γ η a C:ℝ) (hd:3≤d) (hN:0<N) (hη:0<η) [Nonempty (Graph N d)]
    (hr:radius d γ η≤l) (hR:4*l+1≤R)
    (hsmall:err d (radius d γ η) η (error a C d N l (param d η))≤1/16)
    (hB:0≤(error a C d N l (param d η)+finiteReferenceConstant d)/factor d):
    let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
    let cap:=fun (G:Graph N d) (e:OrientedEdge G)=>good R G ∧ P G ∧
      ownClose G e η (center d η) (Vu.DefectKestenMcKayCavityGlue.g d η)
    (𝔼 G:Graph N d,𝔼 e:OrientedEdge G,@ite ℝ (cap G e) (Classical.propDecidable _) (‖cavity G e η‖^2) 0)≤
      64*(33:ℝ)^4*((error a C d N l (param d η)+finiteReferenceConstant d)/factor d/((N:ℝ)*η))+
        1024*(2*mass (fun G=>good R G ∧ ¬P G)+2*bad N d 1 γ η+
            Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True)):=by
  intro P cap
  let p:=fun G:Graph N d=>good R G ∧ P G
  let q:=admiss R (radius d γ η) P
  let B:=(error a C d N l (param d η)+finiteReferenceConstant d)/factor d
  have hz:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
  have hpstep (s:Proposal N d) (hh:guard q s):p (graphOf s):=⟨hh.2.1.1,hh.2.1.2.1⟩
  have hostep (s:Proposal N d) (hh:guard q s):Vu.DefectActualOldCapWardBound.oldClose s η (center d η) (Vu.DefectKestenMcKayCavityGlue.g d η):=by
    apply source_good s hd η hη (radius d γ η) l R hr hR hh.2.1.1 hh.2.1.2.2 (error a C d N l (param d η)) _ hsmall
    intro i j;exact literal_pairs (graphOf s:LocalLaw.RegularGraph N d) hd a C l (param d η) hz hh.2.1.2.1 i j
  have h:=actual_capped_second η hη hN (by omega : 0<d) (center d η) (Vu.DefectKestenMcKayCavityGlue.g d η) (center_norm d η hd hη)
    (cavity_norm d η hd hη) (center_law d η hd hη) q p cap (fun _ _ h=>h.2.2)
    hpstep hostep
  have hh:=actual_rejection R γ η hN (by omega : 0<d) P cap (fun _ _ h=>h.1)
  have hbound:(𝔼 G:Graph N d,@ite ℝ (p G) (Classical.propDecidable _) ((Vu.DefectActualEdgeResolventMoments.signal G η).im/((N:ℝ)*η)) 0)≤B/((N:ℝ)*η):=by
    rw [←Fintype.expect_const (ι:=Graph N d) (B/((N:ℝ)*η))]
    apply Finset.expect_le_expect;intro G _
    by_cases hp:p G
    · rw [if_pos hp]
      exact div_le_div_of_nonneg_right (signal_le G η B hN
        (fun i=>literal_global G hd η hη a C l R hR hp.1 hp.2 i i)) (by positivity)
    · rw [if_neg hp];exact div_nonneg hB (by positivity)
  have hmass:(𝔼 s:Proposal N d,if cap (graphOf s) (firstEdge s) ∧ ¬guard q s then (1:ℝ) else 0)=
      mass (fun s:Proposal N d=>cap (graphOf s) (firstEdge s) ∧ ¬guard q s):=by
    unfold mass;apply Finset.expect_congr rfl;intro s _
    by_cases hx:cap (graphOf s) (firstEdge s) ∧ ¬guard q s
    · simp only [if_pos hx]
    · simp only [if_neg hx]
  have hrej:=hmass.le.trans hh
  simp only [canon] at h hbound hrej ⊢
  have hfinal:=combine _ _ _ _ _ h hbound hrej
  exact hfinal
#print axioms actual
end Vu.DefectActualOwnCavityLaw
