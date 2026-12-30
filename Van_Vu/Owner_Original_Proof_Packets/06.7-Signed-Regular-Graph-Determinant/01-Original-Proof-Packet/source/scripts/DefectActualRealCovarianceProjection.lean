import scripts.DefectActualAlternateRealProjection
import scripts.DefectActualChosenCovariance
/-! Projection of two complex matrix entries to real entries under a
complex phase. Positive and negative phase frequencies must both occur. -/
noncomputable section
open scoped Classical BigOperators
open Vu.DefectActualClippedChartGuards Vu.DefectReversiblePhaseStationarity Vu.DefectCrossProductStability
namespace Vu.DefectActualRealCovarianceProjection
theorem neg_phase (c x:ℝ):star (phase c x)=phase (-c) x:=by
  unfold phase;rw [Complex.star_def,←Complex.exp_conj];simp [map_mul]
theorem average_star {A:Type*} [Fintype A] (p:A→Prop) (f:A→ℂ):
    star (masked p f)=masked p (fun a=>star (f a)):=by
  unfold masked;simp only [Fintype.expect_eq_sum_div_card,star_div₀,star_sum,star_natCast]
  congr 1;apply Finset.sum_congr rfl;intro a _;by_cases h:p a <;> simp [h]
def cov {A:Type*} [Fintype A] (p:A→Prop) (X:A→ℝ) (f g:A→ℂ) (c:ℝ) (b:Bool):ℂ:=
  masked p (fun a=>phase c (X a)*(f a*op b (g a)))
def rcov {A:Type*} [Fintype A] (p:A→Prop) (X:A→ℝ) (f g:A→ℂ) (c:ℝ):ℂ:=
  masked p (fun a=>phase c (X a)*((f a).re:ℂ)*((g a).re:ℂ))
theorem project {A:Type*} [Fintype A] (p:A→Prop) (X:A→ℝ) (f g:A→ℂ) (c:ℝ):
   rcov p X f g c=(cov p X f g c false+cov p X f g c true+
        star (cov p X f g (-c) false)+star (cov p X f g (-c) true))/4:=by
  unfold cov rcov;rw [average_star,average_star];unfold masked
  rw [←Finset.expect_add_distrib,←Finset.expect_add_distrib,←Finset.expect_add_distrib,Finset.expect_div]
  apply Finset.expect_congr rfl;intro a _
  by_cases h:p a
  · simp only [if_pos h,op,Bool.false_eq_true,if_false,if_true,star_mul,neg_phase,neg_neg,star_star,Complex.re_eq_add_conj,Complex.star_def,Complex.conj_conj]
    ring
  · simp [h]
theorem project_bound {a b c d t:ℂ} {M:ℝ} (ha:‖a‖≤M) (hb:‖b-t‖≤M) (hc:‖c‖≤M) (hd:‖d-star t‖≤M):
    ‖(a+b+star c+star d)/4-t/2‖≤M:=by
  rw [show (a+b+star c+star d)/4-t/2=(a+(b-t)+star c+star (d-star t))/4 by simp only [star_sub,star_star];ring]
  rw [norm_div,Complex.norm_ofNat];apply (div_le_iff₀ (by norm_num:0<(4:ℝ))).mpr
  have h₁:=norm_add_le a (b-t);have h₂:=norm_add_le (a+(b-t)) (star c)
  have h₃:=norm_add_le (a+(b-t)+star c) (star (d-star t))
  rw [norm_star] at h₂ h₃
  linarith only [ha,hb,hc,hd,h₁,h₂,h₃]
#print axioms neg_phase
#print axioms average_star
#print axioms project
#print axioms project_bound
end Vu.DefectActualRealCovarianceProjection
