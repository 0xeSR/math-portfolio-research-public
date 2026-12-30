import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/- Exact deterministic microscopic-to-real smoothing comparison on a
finite real spectrum separated from zero. Tightness of the scalar trace
and the no-small-eigenvalue probability are separate stochastic inputs. -/
namespace Vu.DefectMicroscopicGap
open Real Finset
open scoped BigOperators

noncomputable def gapTerm (x Y : ℝ) : ℝ := (1/2)*log (1+(Y/x)^2)

theorem gapTerm_nonnegative (x Y : ℝ) : 0 ≤ gapTerm x Y := by
  unfold gapTerm
  exact mul_nonneg (by norm_num) (log_nonneg (by nlinarith [sq_nonneg (Y/x)]))

theorem gapTerm_bound (x Y δ : ℝ) (hδ : 0<δ) (hx : δ≤|x|) :
    gapTerm x Y ≤ (Y^2*(1+1/δ^2)/2)/(1+x^2) := by
  have hxne : x≠0 := by
    intro h
    subst x
    simp at hx
    linarith
  have hx2 : δ^2≤x^2 := by
    have h := (sq_le_sq₀ hδ.le (abs_nonneg x)).2 hx
    simpa [sq_abs] using h
  have hix : 1/x^2≤1/δ^2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hδ) hx2
  have hlog := log_le_sub_one_of_pos
    (show 0<1+(Y/x)^2 by nlinarith [sq_nonneg (Y/x)])
  unfold gapTerm
  apply (le_div_iff₀ (by positivity : 0<1+x^2)).2
  calc
    (1/2*log (1+(Y/x)^2))*(1+x^2) ≤
      (1/2*(Y/x)^2)*(1+x^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = Y^2*(1+1/x^2)/2 := by
      field_simp [hxne]
      ring
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left
        (add_le_add_left hix 1) (sq_nonneg Y)
      linarith

theorem finite_gap_sum_bound {ι : Type*} [Fintype ι]
    (x : ι→ℝ) (Y δ : ℝ) (hδ : 0<δ) (hgap : ∀ i,δ≤|x i|) :
    0 ≤ ∑ i,gapTerm (x i) Y ∧
      (∑ i,gapTerm (x i) Y) ≤
        (Y^2*(1+1/δ^2)/2)*(∑ i,1/(1+(x i)^2)) := by
  constructor
  · exact sum_nonneg fun i _=>gapTerm_nonnegative (x i) Y
  · calc
      _ ≤ ∑ i, (Y^2*(1+1/δ^2)/2)/(1+(x i)^2) :=
        sum_le_sum fun i _=>gapTerm_bound (x i) Y δ hδ (hgap i)
      _ = _ := by simp only [div_eq_mul_inv,one_mul,mul_sum]

#print axioms gapTerm_bound
#print axioms finite_gap_sum_bound
end Vu.DefectMicroscopicGap
