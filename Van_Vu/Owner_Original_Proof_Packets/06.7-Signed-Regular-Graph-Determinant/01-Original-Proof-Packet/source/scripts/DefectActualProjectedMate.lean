import scripts.DefectActualConditionalStarDifference
/-! A full source-graph chart event, projected to one designated iid
oriented edge, controls that edge's unmoved mate *and* its physical
root-punctured correction. The final marked score is exactly the one
used by the native single-edge switching bound. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualChartLocalSchurData Vu.DefectActualChartNeighborMinor
  Vu.DefectActualCommonStarGeometry Vu.DefectActualRemoteRemainderMoment Vu.DefectActualCoordinateWardLift
  Vu.DefectActualRemoteProfileMoment Vu.DefectActualAssembledChart Vu.DefectActualStarWitness
  Vu.DefectActualSourceRescaling Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps
  Vu.DefectKestenMcKayCavityGlue Vu.DefectActualOldMarkedCavity Vu.DefectActualRootSchurComparison
  Vu.DefectActualConditionalStarDifference Vu.DefectActualRegularSwitchLaw Vu.DefectActualPairedEntryCap
  Vu.DefectActualChartRemoteCaps Vu.DefectActualCappedEdgeMoment Vu.DefectActualTreeCavityNormalization
namespace Vu.DefectActualProjectedMate
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem same_kernel (m h:ℂ) (k:Fin n) (a b:I 1):K₀ m h (k,a.2) (k,b.2)=K₀ m h a b:=by
  rcases a with ⟨u,p⟩;rcases b with ⟨v,q⟩
  have hv:u=v:=Subsingleton.elim _ _
  subst v;cases p <;> cases q <;> simp [K₀,Matrix.one_apply,Vu.DefectActualPairedEntryCap.J,Vu.DefectActualPairedEntryCap.swap]
variable (G:Graph N d) (E:Fin n≃Fin j×Fin d) (o:RootOrder G j) (hd:3≤d) (η:ℝ) (hη:0<η)
  (a C:ℝ) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R) (hg:∀o,graphBallExcess G.val o R≤1)
  (hz:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
local notation "z₀" => ((η:ℂ)*Complex.I)
local notation "m₀" => center d η
local notation "h₀" => g d η
local notation "δ" => err d r η (error a C d N l (param d η))
local notation "η₁" => Vu.DefectActualRootSchurComparison.loss (rootSet o) m₀ δ
local notation "E₀" => event G E o r
local notation "H" => (G.val.adjMatrix ℂ)
local notation "Q" => (green H z₀)
local notation "oneSite" => Vu.DefectActualSameMateMean.site
include hr hR hg hz hη in
theorem caps (hδ:0≤δ) (h1:δ≤1) (small:(j:ℝ)*(‖m₀⁻¹‖*δ)≤1/2) (k:Fin n) (u:OrientedEdge G)
    (hp:Vu.DefectActualRemoteCutMean.projection G (rootSet o) E₀ k u):
      (∀s:I 1,∀v:rootSet o,‖Q (oneSite u s) v.val‖≤δ) ∧
      (∀s b:I 1,‖Q (oneSite u s) (oneSite u b)-K₀ m₀ h₀ s b‖≤δ) ∧
      ∀s b:I 1,‖maskedDeletedGreen H (rootSet o) z₀ (oneSite u s) (oneSite u b)-K₀ m₀ h₀ s b‖≤η₁:=by
  obtain ⟨e,rfl,_hk,he⟩:=hp
  let t:=chart G E o e
  have p(s:I 1):v G t E (k,s.2)=oneSite (e k) s:=remote_eq G E o e (k,s.2)
  have hpos:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
  constructor
  · intro s w
    obtain ⟨i,hi⟩:=tag_surj G t w
    have hh:=Vu.DefectActualChartRemoteCaps.remote_root G t E hd η hη a C r l R hr hR hg he.2 hz (k,s.2) i
    rw [←p s,←hi];exact hh
  constructor
  · intro s b
    have q:=actual_old G hd η hη (v G t E) r l R hr hR hg (Vu.DefectActualMarkedStarGeometry.trees G t E r he.1)
      (Vu.DefectActualMarkedStarGeometry.mates G t E) (Vu.DefectActualMarkedStarGeometry.separated G t E r he.2)
      (error a C d N l (param d η)) (fun x y=>literal_pairs (G:LocalLaw.RegularGraph N d) hd a C l (param d η) hpos hz _ _) (k,s.2) (k,b.2)
    rw [p s,p b,same_kernel m₀ h₀ k s b] at q;exact q
  · intro s b
    have q:=Vu.DefectActualChartRemoteMinor.physical G t E hd η hη a C r l R hr hR hg he.1 he.2 hz hδ h1 small (k,s.2) (k,b.2)
    rw [p s,p b,same_kernel m₀ h₀ k s b] at q;exact q
include hr hR hg hz hη in
theorem actual (w:sample G n) (hw:E₀ w) (hδ:0≤δ) (h1:δ≤1) (small:(j:ℝ)*(‖m₀⁻¹‖*δ)≤1/2)
    (heps:max δ η₁≤1/16) (k:Fin n):
    let T:=rootSet o
    (𝔼 u:OrientedEdge G,Vu.DefectActualPuncturedOwnLaw.cutScore G T η (Vu.DefectActualRemoteCutMean.projection G T E₀ k) u)≤
      2*(𝔼 u:OrientedEdge G,if ownClose G u η m₀ h₀ then ‖cavity G u η‖^2 else 0)+
      663552*((Fintype.card (T×T):ℝ)^2*(2*(Fintype.card T:ℝ)*‖m₀⁻¹‖)^2*δ^2*((‖m₀‖+δ)/η)/(N:ℝ)):=by
  intro T
  let P:=Vu.DefectActualRemoteCutMean.projection G T E₀ k
  have hs:Fintype.card T=j:=root_card G (chart G E o w) r hw.2
  have hrw:=root_block G (chart G E o w) hd η hη a C r l R hr hR hg hw.1 hw.2 hz
  have hlim:(Fintype.card T:ℝ)*(‖m₀⁻¹‖*δ)≤1/2:=by rwa [hs]
  have hm:m₀≠0:=by intro he;exact g_ne_zero d η hd hη (by simpa only [he,zero_mul,add_zero,mul_one] using center_law d η hd hη)
  have hpos:0<((η:ℂ)*Complex.I).im:=by simpa [Complex.mul_im] using hη
  have cap:=caps G E o hd η hη a C r l R hr hR hg hz hδ h1 small k
  refine Vu.DefectActualPuncturedOwnLaw.actual G (by omega) T η hη m₀ h₀ (max δ η₁) (2*(Fintype.card T:ℝ)*‖m₀⁻¹‖) (‖m₀‖+δ) δ
    (cavity_norm d η hd hη) (center_law d η hd hη) (hδ.trans (le_max_left _ _)) heps (by positivity) ?_ ?_ P (fun u=>ownClose G u η m₀ h₀) ?_ ?_ ?_ ?_
  · intro u v
    exact Vu.DefectActualRootInverseCap.inverse_entry _ m₀ δ (Vu.DefectActualRootInverseCap.principal_unit T H (Vu.DefectActualSpectralLog.shifted_adjacency_hermitian G) z₀ hpos) hm hδ hrw hlim u v
  · intro u
    have hx:=hrw u u
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at hx
    have h:=norm_add_le (Q u.val u.val-m₀) m₀;rw [sub_add_cancel] at h
    exact (Complex.im_le_norm _).trans (h.trans ((add_le_add_right hx _).trans_eq (add_comm _ _)))
  · intro u hu s b;exact ((cap u hu).2.1 s b).trans ((le_max_left _ _).trans heps)
  · intro u hu;exact (cap u hu).1
  · intro u hu x y;exact ((cap u hu).2.1 x y).trans (le_max_left _ _)
  · intro u hu x y;exact ((cap u hu).2.2 x y).trans (le_max_right _ _)
#print axioms caps
#print axioms actual
end Vu.DefectActualProjectedMate
