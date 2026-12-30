import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic
open Finset Submodule
open scoped InnerProductSpace
namespace SpielmanGSWGeneral
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def energy (V : Submodule ℝ E) (v : E) : ℝ := ‖V.starProjection v‖^2

lemma energy_nonneg (V : Submodule ℝ E) (v : E) : 0≤energy V v := by
  unfold energy
  positivity

lemma energy_le_norm (V : Submodule ℝ E) (v : E) : energy V v ≤ ‖v‖^2 := by
  unfold energy
  exact pow_le_pow_left₀ (norm_nonneg _) (V.norm_starProjection_apply_le v) 2

lemma projection_nested {W V : Submodule ℝ E} (h : W≤V) (v : E) :
    W.starProjection (V.starProjection v) = W.starProjection v := by
  exact congrArg (fun x : W => (x : E)) (orthogonalProjection_starProjection_of_le h v)

lemma energy_diff {W V : Submodule ℝ E} (h : W≤V) (v : E) :
    energy V v - energy W v = ‖V.starProjection v - W.starProjection v‖^2 := by
  have horth : ⟪V.starProjection v-W.starProjection v,W.starProjection v⟫_ℝ=0 := by
    rw [← projection_nested h v]
    exact W.starProjection_inner_eq_zero _ _ (W.starProjection_apply_mem _)
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [sub_add_cancel] at he
  unfold energy
  linarith

lemma energy_mono {W V : Submodule ℝ E} (h : W≤V) (v : E) :
    energy W v ≤ energy V v := by
  have he := energy_diff h v
  nlinarith [sq_nonneg ‖V.starProjection v-W.starProjection v‖]

lemma inner_projection_diff {W V : Submodule ℝ E} (h : W≤V) (v w : E)
    (hw : w∈V) (horth : w∈Wᗮ) :
    ⟪w,v⟫_ℝ=⟪w,V.starProjection v-W.starProjection v⟫_ℝ := by
  have ha : ⟪v-V.starProjection v,w⟫_ℝ=0 := V.starProjection_inner_eq_zero _ _ hw
  have hb : ⟪W.starProjection v,w⟫_ℝ=0 := horth _ (W.starProjection_apply_mem _)
  rw [inner_sub_left] at ha
  rw [real_inner_comm v w,real_inner_comm (V.starProjection v-W.starProjection v) w,inner_sub_left]
  linarith

theorem direction_energy_bound {W V : Submodule ℝ E} (h : W≤V) (v w : E)
    (hw : w∈V) (horth : w∈Wᗮ) (hn : ‖w‖≤1) :
    ⟪w,v⟫_ℝ^2 ≤ energy V v-energy W v := by
  rw [energy_diff h v,inner_projection_diff h v w hw horth]
  have hc := abs_real_inner_le_norm w (V.starProjection v-W.starProjection v)
  have hd := hc.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  rw [one_mul] at hd
  have he := pow_le_pow_left₀ (abs_nonneg _) hd 2
  simpa [sq_abs] using he

/-- Scalar potential for one active pivot phase: a convex combination of
energy in the phase-start span and energy in the current nonpivot span. -/
def potential (Z W : ℝ) (q : ℝ) : ℝ := (1-q^2)*(Z-W)+W

lemma potential_nonneg {Z W q : ℝ} (hW : 0≤W) (hZW : W≤Z) (hq : |q|≤1) :
    0≤potential Z W q := by
  have hqs : q^2≤1 := by nlinarith [(abs_le.mp hq).1,(abs_le.mp hq).2]
  unfold potential
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hqs) (sub_nonneg.mpr hZW)) hW

lemma potential_le_phase {Z W q : ℝ} (hZW : W≤Z) :
    potential Z W q ≤ Z := by
  unfold potential
  nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hZW)]

lemma potential_shrink_nonpivot {Z W W' q : ℝ} (h : W'≤W) :
    potential Z W' q ≤ potential Z W q := by
  unfold potential
  nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr h)]

lemma potential_pivot_frozen {Z W q : ℝ} (hq : |q|=1) :
    potential Z W q = W := by
  have hq2 : q^2=1 := by rw [← sq_abs q,hq]; norm_num
  unfold potential
  rw [hq2]
  ring

/-- Centered two-endpoint move: expected current-phase potential drop exactly
pays the conditional second moment of the pivot displacement times D-energy. -/
lemma potential_step_identity (Z W q a b p : ℝ)
    (hc : p*a + (1-p)*b=0) :
    p*potential Z W (q+a)+(1-p)*potential Z W (q+b) +
      (p*a^2+(1-p)*b^2)*(Z-W)=potential Z W q := by
  unfold potential
  linear_combination (-2*q*(Z-W))*hc

#print axioms energy_diff
#print axioms direction_energy_bound
#print axioms potential_step_identity
end
end SpielmanGSWGeneral
