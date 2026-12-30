import scripts.DefectActualAlternateDriftEnvelope
/-! Projection needed for the real log-determinant drift. The mark is
complex, so Re cannot be pulled outside the weighted expectation.
Use conjugated graph marks and the actual complex uniform estimate. -/
noncomputable section
open LocalLaw Filter
open scoped Classical BigOperators Topology ComplexConjugate
open Vu.DefectActualDeletedPairComparison Vu.DefectActualTreeCavityNormalization
open Vu.DefectActualAlternateNativeError Vu.DefectActualAlternateFiniteDrift Vu.DefectActualClippedChartGuards
 Vu.DefectActualOrdinaryRejection Vu.DefectActualRegularSwitchLaw Vu.DefectActualSourceRescaling
 Vu.DefectActualTraceWindowEnvelope Vu.DefectUniformGraphEndpoint Vu.DefectActualAlternateJetWindow
 Vu.DefectActualAlternateScaledDrift Vu.DefectActualNativeMomentWindow Vu.DefectActualLocalStarScale
namespace Vu.DefectActualAlternateRealProjection
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def reAlt (N d R r:ℕ) (η:ℝ) (P:Graph N d→Prop) (F:Graph N d→ℂ):ℂ:=
    masked (guard (admiss R r P)) (fun t=>F (graphOf t)*((Y η t).re:ℂ))
theorem proj {A:Type*} [Fintype A] (p:A→Prop) (F Y:A→ℂ):
  masked p (fun a=>F a*((Y a).re:ℂ))=(masked p (fun a=>F a*Y a)+star (masked p (fun a=>star (F a)*Y a)))/2:=by
  have hstar (g:A→ℂ):star (𝔼 i:A,g i)=𝔼 i:A,star (g i):=by simp only [Fintype.expect_eq_sum_div_card,star_div₀,star_sum,star_natCast]
  unfold masked;rw [hstar,←Finset.expect_add_distrib,Finset.expect_div]
  apply Finset.expect_congr rfl;intro a _
  by_cases h:p a
  · simp only [if_pos h,star_mul,star_star,Complex.re_eq_add_conj,Complex.star_def, map_mul, Complex.conj_conj];ring
  · simp [h]
theorem re_bound {w:ℝ} {n:ℕ} {a b:ℂ} (ha:(n:ℝ)*‖a‖≤w) (hb:(n:ℝ)*‖b‖≤w):
  (n:ℝ)*‖(a+star b)/2‖≤w:=by
  rw [norm_div,Complex.norm_ofNat];have ht:=norm_add_le a (star b);rw [norm_star] at ht
  have hh:=mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
  linarith only [hh,ha,hb]
theorem point (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
  ∃C K:ℝ,0≤C ∧0≤K ∧∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let η:=w.2;let R:=logarithmicRadius (c/4) d N
    Nonempty (Graph N d)→1/(N:ℝ)≤η→Real.log (N:ℝ)^400≤(N:ℝ)*(param d η).im→
    ∀F:Graph N d→ℂ,(∀G,‖F G‖≤1) →
     (N:ℝ)*‖reAlt N d R (radius d γ η) η (spec N d β η hd) F‖≤C*q d N β γ η+ledger N d R K η:=by
  obtain ⟨C,K,hC,hK,hh⟩:=Vu.DefectActualAlternateScaledDrift.point d c β γ hd hc hc₁ hβ hβc hγ hγβ
  refine ⟨C,K,hC,hK,?_⟩;filter_upwards [hh] with w hw;intro N η R hG hη hX F hF
  rw [reAlt,proj];apply re_bound (hw hG hη hX F hF)
  exact hw hG hη hX (fun G=>star (F G)) (fun G=>by simpa using hF G)
#print axioms proj
#print axioms re_bound
#print axioms point
end Vu.DefectActualAlternateRealProjection
