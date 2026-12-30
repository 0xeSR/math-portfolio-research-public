import scripts.DefectHighHeightStart
import Mathlib.Tactic

/-! Turn the actual uniform graph high-height absolute-mean bound into
deterministic uniqueness of the centering constant, with any good set
whose asymptotic proportion is bounded away from zero. -/
noncomputable section
open scoped Classical BigOperators Topology
open Filter LocalLaw
namespace Vu.DefectHighHeightCenter
open Vu.DefectHighHeightStart
theorem center_compare {α : Type*} [Fintype α] [Nonempty α]
    (good : Finset α) (f : α → ℝ) (N L₁ L₂ C e : ℝ)
    (hN : 0<N) (hC : 0≤C) (hgood : (Fintype.card α:ℝ)≤2*(good.card:ℝ))
    (hmean : (∑ a, |f a-N*L₁|)/(Fintype.card α:ℝ) ≤ C)
    (hp : ∀ a∈good, |f a/N-L₂| ≤ e) :
    |L₁-L₂| ≤ e+2*C/N := by
  have hcard : 0<(Fintype.card α:ℝ) := by exact_mod_cast Fintype.card_pos
  have hg : 0<(good.card:ℝ) := by linarith
  have hm := (div_le_iff₀ hcard).1 hmean
  have hx : ∀ a∈good, N*(|L₁-L₂|-e)≤|f a-N*L₁| := by
    intro a ha
    have htri := abs_sub_le L₁ (f a/N) L₂
    have heq : |L₁-f a/N|=|f a-N*L₁|/N := by
      rw [abs_sub_comm,show f a/N-L₁=(f a-N*L₁)/N by field_simp,abs_div,abs_of_pos hN]
    rw [heq] at htri
    have h := hp a ha
    have hh : |L₁-L₂|-e≤|f a-N*L₁|/N := by linarith
    linarith [(le_div_iff₀ hN).1 hh]
  have hsum : (good.card:ℝ)*(N*(|L₁-L₂|-e))≤C*(Fintype.card α:ℝ) := by
    calc
      _ = ∑ a∈good, N*(|L₁-L₂|-e) := by simp
      _ ≤ ∑ a∈good, |f a-N*L₁| := Finset.sum_le_sum hx
      _ ≤ ∑ a, |f a-N*L₁| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
      _ ≤ _ := hm
  have h₂ := mul_le_mul_of_nonneg_left hgood hC
  have h₃ : N*(|L₁-L₂|-e)≤2*C := by
    apply le_of_mul_le_mul_left _ hg
    calc
      _ ≤ C*(Fintype.card α:ℝ) := hsum
      _ ≤ C*(2*(good.card:ℝ)) := h₂
      _ = _ := by ring
  have hh : |L₁-L₂|-e≤2*C/N := (le_div_iff₀ hN).2 (by linarith)
  linarith

theorem center_equal_of_error_tendsto (L₁ L₂ : ℝ) (err : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, |L₁-L₂|≤err n)
    (ht : Tendsto err atTop (𝓝 0)) : L₁=L₂ := by
  have hzero : |L₁-L₂|≤0 := ge_of_tendsto (x := (atTop : Filter ℕ)) ht h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))

theorem actual_tree_center_compare {N d : ℕ} [Nonempty (RegularGraph N d)]
    (hd : 3≤d) (hN : 0<N) (H L e : ℝ) (hH : 0<H)
    (hdH : (d:ℝ)<H) (hR : R d<H) (good : Finset (RegularGraph N d))
    (hg : (Fintype.card (RegularGraph N d):ℝ)≤2*(good.card:ℝ))
    (hp : ∀ g∈good, |Vu.DefectUniformGraphEndpoint.smoothedLogDet (asEndpoint g) H/(N:ℝ)-L|≤e) :
    |treePotential d H-L| ≤ e+2*((C d*ratio d H/2)/(1-ratio d H))/(N:ℝ) := by
  apply center_compare good (fun g=>Vu.DefectUniformGraphEndpoint.smoothedLogDet (asEndpoint g) H)
  · positivity
  · have hh := ratio_lt_one hH hR
    unfold C ratio
    exact div_nonneg (by positivity) (sub_nonneg.mpr hh.le)
  · exact hg
  · exact actual_tree_center_mean_bound hd hN H hH hdH hR
  · exact hp
#print axioms center_compare
#print axioms center_equal_of_error_tendsto
#print axioms actual_tree_center_compare
end Vu.DefectHighHeightCenter
