import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ModCases

/-! Uniform high-imaginary-height logdet start:
a geometric bound on the expected absolute series coefficients suffices
for an O(1) mean absolute discrepancy with no variance estimate. -/
noncomputable section
open scoped BigOperators Classical
namespace Vu.DefectHighHeightSeries

theorem finite_average_abs_tsum_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (a : Ω → ℕ → ℝ) (B r : ℝ) (hB : 0≤B) (hr : 0≤r) (hr1 : r<1)
    (h : ∀ k, (∑ w : Ω, |a w k|) ≤ (Fintype.card Ω : ℝ)*B*r^k) :
    (∑ w : Ω, |∑' k, a w k|)/(Fintype.card Ω : ℝ) ≤ B/(1-r) := by
  have hcard : (0:ℝ)<Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hg : Summable (fun k : ℕ => (Fintype.card Ω : ℝ)*B*r^k) :=
    (summable_geometric_of_lt_one hr hr1).mul_left _
  have hs : Summable (fun k : ℕ => ∑ w : Ω, |a w k|) :=
    Summable.of_nonneg_of_le (fun k => Finset.sum_nonneg (fun i hi => abs_nonneg _)) h hg
  have hw (w : Ω) : Summable (fun k => |a w k|) := by
    apply Summable.of_nonneg_of_le (fun k => abs_nonneg _) _ hs
    intro k
    exact Finset.single_le_sum (f := fun i : Ω => |a i k|)
      (fun i _ => abs_nonneg (a i k)) (Finset.mem_univ w)
  apply (div_le_iff₀ hcard).2
  calc
    (∑ w : Ω, |∑' k, a w k|) ≤ ∑ w : Ω, ∑' k, |a w k| := by
      apply Finset.sum_le_sum
      intro w _
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hw w) :
           ‖∑' k, a w k‖ ≤ ∑' k, ‖a w k‖)
    _ = ∑' k, ∑ w : Ω, |a w k| :=
      (Summable.tsum_finsetSum (fun w _ => hw w)).symm
    _ ≤ ∑' k : ℕ, (Fintype.card Ω : ℝ)*B*r^k := Summable.tsum_le_tsum h hs hg
    _ = B/(1-r)*(Fintype.card Ω : ℝ) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr1]
      rw [div_eq_mul_inv]
      ring

#print axioms finite_average_abs_tsum_le
end Vu.DefectHighHeightSeries
