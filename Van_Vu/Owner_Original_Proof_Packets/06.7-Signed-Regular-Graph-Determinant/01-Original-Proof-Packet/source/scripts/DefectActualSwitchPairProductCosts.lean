import scripts.DefectActualSwitchPairResponses
import scripts.DefectActualCubicMomentWindow
/-! Absolute errors in replacing the variance and mixed moment by
physical real deleted-entry products, plus the switched phase Taylor cost. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectKestenMcKayCavityGlue Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualOldMarkedCavity Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion
 Vu.DefectActualSourceRescaling Vu.DefectActualOrdinaryRejection Vu.DefectActualDeletedPairComparison
 Vu.DefectActualAlternateLinearMean Vu.DefectActualAlternateRational Vu.DefectActualAlternatePhaseBridge
 Vu.DefectActualCompressedCoordinates Vu.DefectActualPhysicalLinearCoordinates
namespace Vu.DefectActualSwitchPairProductCosts
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem products (K E t S a b A B:ℝ) (hK:0≤K) (hE:0≤E) (hE1:E≤1) (ht:0≤t) (htext:t≤E) (hs:t^2≤S)
 (ha:|a|≤K*t) (hb:|b|≤K*t) (hea:|a-A|≤K*E*t) (heb:|b-B|≤K*E*t):
 |a^2-A^2|≤(3*K^2+K^3)*E*S ∧ |a*b-A*B|≤(3*K^2+K^3)*E*S ∧ |a|^2*|b|≤(3*K^2+K^3)*E*S:=by
  have hE':E*t≤t:=mul_le_of_le_one_left ht hE1
  have ha':|A|≤2*K*t:=by
    have htri:=abs_add_le a (A-a);rw [add_sub_cancel,abs_sub_comm A a] at htri
    nlinarith only [htri,ha,hea,mul_le_mul_of_nonneg_left hE' hK]
  have hsum:|a+A|≤3*K*t:=by linarith only [abs_add_le a A,ha,ha']
  have hS:0≤S:=(sq_nonneg _).trans hs
  have hval:3*K^2*E*t^2≤(3*K^2+K^3)*E*S:=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (pow_nonneg hK _)) hE) hs (sq_nonneg _) (by positivity)
  refine ⟨?_,?_,?_⟩
  · rw [show a^2-A^2=(a-A)*(a+A) by ring,abs_mul]
    exact (mul_le_mul hea hsum (abs_nonneg _) (by positivity)).trans (by nlinarith only [hval])
  · rw [show a*b-A*B=(a-A)*b+A*(b-B) by ring]
    apply (abs_add_le ..).trans;rw [abs_mul,abs_mul]
    nlinarith only [mul_le_mul hea hb (abs_nonneg _) (by positivity),mul_le_mul ha' heb (abs_nonneg _) (by positivity),hval]
  · have h3:t^2*t≤S*E:=mul_le_mul hs htext ht hS
    have hbound:=mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 2) hb (abs_nonneg _) (sq_nonneg _)
    nlinarith only [hbound,mul_le_mul_of_nonneg_left h3 (pow_nonneg hK 3),mul_nonneg (mul_nonneg (sq_nonneg K) hE) hS]
def test {N d:ℕ} (b:Fin 3) (η:ℝ) (q:Proposal N d→Prop) (s:Proposal N d):ℝ:=
  let Δ:=Real.log ‖graphRatio (switchEquiv N d q) graphOf η s‖;let O:=(oldQ η s).re;let k:=(1-(g d η)^2)⁻¹
  let D:=cut s η;let V:=((2*k)*mix D).re;let B:=(k*D Vu.DefectActualPhysicalLinearCoordinates.a Vu.DefectActualPhysicalLinearCoordinates.b).re
  ![|Δ^2-V^2|,|Δ*O-V*B|,|Δ|^2*|O|] b
theorem actual:∃K:ℝ,0≤K ∧∀N d:ℕ,∀(s:Proposal N d)(η a₀ C:ℝ)(r l R:ℕ)(hd:3≤d)(hη:0<η),
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a₀ l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a₀ C d N l (param d η));let q:=admiss R r P;let x:=dev s η (center d η) (p₀ d η)
  r≤l → 4*l+1≤R → 0≤E → 168*E≤1/2 → guard q s → ∀b:Fin 3,test b η q s≤K*E*∑j,‖x j‖^2:=by
  obtain ⟨K,hK,hh⟩:=Vu.DefectActualSwitchPairResponses.actual
  refine ⟨3*K^2+K^3,by positivity,?_⟩;intro N d s η a₀ C r l R hd hη P E q x hr hR hE hs hg b
  obtain ⟨ha,hb,hea,heb⟩:=hh N d s η a₀ C r l R hd hη hr hR hE hs hg
  have hx:‖x‖≤E:=Vu.DefectActualAlternateAcceptedRemainder.cap s hd η a₀ C hη r l R hr hR hE hg
  obtain ⟨hz₁,hz₂,hz₃⟩:=products K E ‖x‖ _ _ _ _ _ hK hE (by linarith only [hs]) (norm_nonneg _) hx (Vu.DefectAlternateNormedJet.sq_sup x) ha hb hea heb
  fin_cases b <;> first | exact hz₁ | exact hz₂ | exact hz₃
#print axioms products
#print axioms actual
end Vu.DefectActualSwitchPairProductCosts
