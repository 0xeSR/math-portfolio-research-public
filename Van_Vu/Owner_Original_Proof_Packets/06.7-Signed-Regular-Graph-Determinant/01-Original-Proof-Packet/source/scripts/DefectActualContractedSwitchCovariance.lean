import scripts.DefectActualRealPhysicalCovariance
import scripts.DefectActualFourSupportContraction
/-! Signed four-support contraction of the actual deleted entries;
tree/cavity angular factors cancel identically at every positive height. -/
noncomputable section
open LocalLaw
open scoped Classical BigOperators
open Vu.DefectUniformGraphEndpoint Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualLocalStarScale Vu.DefectActualNativeMomentWindow Vu.DefectActualDeletedPairComparison
 Vu.DefectReversiblePhaseStationarity Vu.DefectActualSwitchTransportODE Vu.DefectActualPhysicalCovarianceReduction
 Vu.DefectActualRealCovarianceProjection Vu.DefectActualRealPhysicalCovariance
 Vu.DefectActualEdgeResolventMoments Vu.DefectActualTreeCavityNormalization Vu.DefectActualFourSupportContraction
namespace Vu.DefectActualContractedSwitchCovariance
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def raw (η c:ℝ) (q:Proposal N d→Prop) (i j:J):ℂ:=
  rcov (guard q) (fun s=>centeredX η (graphOf s)) (z η (first i) (last i)) (z η (first j) (last j)) c
def θ (R:ℕ) (P:Graph N d→Prop) (η c:ℝ):ℂ:=masked (Ω R P) (fun G=>phase c (centeredX η G)*((((signal G η).im/η):ℝ):ℂ))
def κ (d:ℕ) (η:ℝ):ℂ:=((1+(cavityU d η:ℂ)^2))⁻¹
theorem positive (d:ℕ) (η:ℝ):1+(cavityU d η:ℂ)^2≠0 ∧ ‖κ d η‖≤1:=by
  have h:1+(cavityU d η:ℂ)^2=(((1+(cavityU d η)^2):ℝ):ℂ):=by push_cast;rfl
  have h1:1≤1+(cavityU d η)^2:=by linarith only [sq_nonneg (cavityU d η)]
  refine ⟨by rw [h];exact Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le h1).ne',?_⟩
  rw [κ,h,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le h1)];exact inv_le_one_of_one_le₀ h1
theorem lead (R:ℕ) (P:Graph N d→Prop) (η c:ℝ) (i j:J):
  target R η c P true (first i) (last i) (first j) (last j)=
      (if i=j then (1+(cavityU d η:ℂ)^2)^2*θ R P η c else 0):=by
  by_cases h:i=j
  · have hx:=((supports.2 i j).mpr h)
    rw [if_pos h];unfold target θ masked
    simp only [signalTerm,if_pos (And.intro rfl hx)];rw [Finset.mul_expect]
    apply Finset.expect_congr rfl;intro G _;by_cases p:Ω R P G <;> simp [p,h];ring
  · have hx:=mt (supports.2 i j).mp h
    simp [target,signalTerm,h,hx,masked]
set_option maxHeartbeats 1000000 in
theorem point (R:ℕ) (η γ β c M:ℝ) (hd:3≤d)
  (h:∀ (v:ℝ),v=c ∨ v= -c→∀(b:Bool)(i j k t:Fin 4),i≠j→k≠t→ ‖Vu.DefectActualCovarianceNativeWindow.diff N d R γ β η v hd b i j k t‖≤M):
  let P:=spec N d β η hd;let p:=admiss R (radius d γ η) P;let A:=fun i j:J=>(N:ℂ)*raw η c p i j
  let k:=κ d η;let W:=θ R P η c
  ‖4*k^2*(∑i:J,∑j:J,σ i*σ j*A i j)-8*W‖≤64*M ∧
  ‖2*k^2*(∑i:J,σ i*A i 2)+W‖≤8*M:=by
  intro P p A k W;let a:ℂ:=1+(cavityU d η:ℂ)^2;let t:=a^2*W/2
  have hpair(i j:J):‖A i j-(if i=j then t else 0)‖≤M:=by
    have hp:=reduce R η γ β c M hd (first i) (last i) (first j) (last j) (fun v hv b=>h v hv b _ _ _ _ (supports.1 i) (supports.1 j))
    change ‖A i j-target R η c P true (first i) (last i) (first j) (last j)/2‖≤M at hp
    rw [lead] at hp;by_cases hi:i=j <;> simpa only [hi,if_true,if_false,eq_self,zero_div,t,W,a] using hp
  obtain ⟨h₁,h₂⟩:=quadratic A t M hpair
  obtain ⟨ha,hk⟩:=positive d η
  have hk':‖k‖^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hk 2
  have id₁:4*k^2*(4*t)=8*W:=by unfold k κ t a;field_simp [ha];ring
  have id₂:2*k^2*t=W:=by unfold k κ t a;field_simp [ha];ring
  constructor
  · rw [←id₁,←mul_sub,norm_mul,norm_mul,norm_pow,Complex.norm_ofNat]
    nlinarith only [mul_le_mul (show 4*‖k‖^2≤4 by linarith only [hk']) h₁ (norm_nonneg _) (by norm_num:0≤(4:ℝ))]
  · rw [←id₂,←mul_add,norm_mul,norm_mul,norm_pow,Complex.norm_ofNat]
    nlinarith only [mul_le_mul (show 2*‖k‖^2≤2 by linarith only [hk']) h₂ (norm_nonneg _) (by norm_num:0≤(2:ℝ))]
#print axioms lead
#print axioms positive
#print axioms point
end Vu.DefectActualContractedSwitchCovariance
