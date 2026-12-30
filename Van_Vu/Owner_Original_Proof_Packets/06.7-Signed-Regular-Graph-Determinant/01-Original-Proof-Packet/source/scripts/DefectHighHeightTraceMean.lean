import scripts.DefectNBWalkTrace
import LocalLaw.BadCenterCycleCounting
import Mathlib.Tactic

/-! Actual finite uniform regular graph trace mean bound at all lengths.
Combines independently source-checked upstream non-tree-center expectation
with independently checked actual nonbacktracking trace theorem. When
the switching budget fails, the deterministic trace bound and the failed
budget imply a geometric bound as well; no limiting simplicity input. -/
noncomputable section
open scoped Classical BigOperators
open Matrix LocalLaw Vu.DefectNBWalkTrace
namespace Vu.DefectHighHeightTraceMean

variable {N d : ℕ}

def traceExcess (g : RegularGraph N d) (l : ℕ) : ℝ :=
    |((Matrix.trace (g.graph.adjMatrix ℕ ^ l) : ℕ):ℝ)-
      (N * treeReturnCount d l : ℕ)|

theorem traceExcess_point (g : RegularGraph N d) (l : ℕ) :
    traceExcess g l ≤ ((nonTreeCenters g.graph l).card : ℝ)*(d:ℝ)^l := by
  obtain ⟨hlo,hhi⟩ := actual_return_trace_bound g.graph d g.regular l
  have hl : ((N * treeReturnCount d l : ℕ) : ℝ) ≤
      ((Matrix.trace (g.graph.adjMatrix ℕ ^ l) : ℕ):ℝ) := by
    rw [Fintype.card_fin] at hlo
    exact_mod_cast hlo
  have hh : ((Matrix.trace (g.graph.adjMatrix ℕ ^ l) : ℕ):ℝ) ≤
      ((N * treeReturnCount d l : ℕ) : ℝ) + ((nonTreeCenters g.graph l).card : ℝ)*(d:ℝ)^l := by
    change Matrix.trace (g.graph.adjMatrix ℕ ^ l) ≤
      Fintype.card (Fin N) * treeReturnCount d l + (nonTreeCenters g.graph l).card*d^l at hhi
    rw [Fintype.card_fin] at hhi
    exact_mod_cast hhi
  rw [traceExcess,abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

theorem traceExcess_le_total (g : RegularGraph N d) (l : ℕ) :
    traceExcess g l ≤ (N:ℝ)*(d:ℝ)^l := by
  apply (traceExcess_point g l).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : (nonTreeCenters g.graph l).card ≤ N :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  exact_mod_cast h

theorem twice_succ_le_pow (l : ℕ) : 2*l+2 ≤ 2^(l+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ]
    omega

/-- If the finite switching budget holds, the actual source yields the
sharp polynomial-times-exponential mean bound. -/
theorem expected_traceExcess_budget (l K : ℕ) (hd : 3≤d) (hN : 0<N)
    (hK : 2*l+1≤K) (hbudget : 2*K*RegularGraph.patternSwitchSlack d K ≤ N*d) :
    (∑ g : RegularGraph N d, g.weight * traceExcess g l) ≤
      ((2*(d+1)*(2*l+2)^2*(d-1)^(3*l+1) : ℕ):ℝ)*(d:ℝ)^l := by
  calc
    _ ≤ ∑ g : RegularGraph N d, g.weight *
        (((nonTreeCenters g.graph l).card : ℝ)*(d:ℝ)^l) :=
      Finset.sum_le_sum (fun g _ => mul_le_mul_of_nonneg_left
        (traceExcess_point g l) g.weight_nonnegative)
    _ = (∑ g : RegularGraph N d, g.weight*((nonTreeCenters g.graph l).card:ℝ))*(d:ℝ)^l := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (RegularGraph.expected_badCenters_bound l K hd hK hN hbudget) (by positivity)

/-- All lengths, including those too large for the switching budget.
The latter case only needs the deterministic row sum bound. -/
theorem expected_traceExcess_geometric [Nonempty (RegularGraph N d)]
    (l : ℕ) (hd : 3≤d) (hN : 0<N) :
    (∑ g : RegularGraph N d, g.weight * traceExcess g l) ≤
      ((8*(d+1)*(d-1)+16*(d*(d+2)+1) : ℕ):ℝ) *
        (((4*d*(d-1)^3 : ℕ):ℝ)^l) := by
  have hl := twice_succ_le_pow l
  let q := d-1
  let C := 8*(d+1)*q+16*(d*(d+2)+1)
  let R := 4*d*q^3
  have hq : 1≤q := by dsimp [q]; omega
  have hpowEq : ((2:ℕ)^(l+1))^2 = 4*4^l := by
    calc
      _ = (2^2)^(l+1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = _ := by norm_num [pow_succ] <;> ring
  have hpow : (2*l+2)^2 ≤ 4*4^l := (Nat.pow_le_pow_left hl 2).trans_eq hpowEq
  change _ ≤ (C:ℝ)*(R:ℝ)^l
  by_cases hs : 2*(2*l+1)*RegularGraph.patternSwitchSlack d (2*l+1) ≤ N*d
  · apply (expected_traceExcess_budget l (2*l+1) hd hN le_rfl hs).trans
    have hnat : (2*(d+1)*(2*l+2)^2*q^(3*l+1))*d^l ≤ C*R^l := by
      calc
        _ ≤ (2*(d+1)*(4*4^l)*q^(3*l+1))*d^l := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow))
        _ = (8*(d+1)*q)*(4*d*q^3)^l := by
          rw [pow_succ q (3*l), pow_mul q 3 l, mul_pow, mul_pow]
          ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    exact_mod_cast hnat
  · have hNd : N*d < 4*(2*l+1)*(d*(d+2)+(2*l+1)) := by
      unfold RegularGraph.patternSwitchSlack at hs
      push_neg at hs
      nlinarith
    have hNle : N ≤ N*d := by
      simpa using Nat.mul_le_mul_left N (show 1≤d by omega)
    have hKle : 2*l+1 ≤ 2^(l+1) := by omega
    have ha : d*(d+2)+(2*l+1) ≤ (d*(d+2)+1)*(2^(l+1)) := by
      have hp : 1≤2^(l+1) := Nat.succ_le_iff.mpr (by positivity)
      calc
        _ ≤ d*(d+2)*2^(l+1)+2^(l+1) :=
          Nat.add_le_add (by simpa using Nat.mul_le_mul_left (d*(d+2)) hp) hKle
        _ = _ := by ring
    have hbound : N ≤ 16*(d*(d+2)+1)*4^l := by
      calc
        _ ≤ N*d := hNle
        _ ≤ 4*(2*l+1)*(d*(d+2)+(2*l+1)) := hNd.le
        _ ≤ 4*2^(l+1)*((d*(d+2)+1)*2^(l+1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hKle) ha
        _ = (4*(d*(d+2)+1))*(2^(l+1))^2 := by ring
        _ = _ := by rw [hpowEq]; ring
    have hmean : (∑ g : RegularGraph N d, g.weight * traceExcess g l) ≤
        (N:ℝ)*(d:ℝ)^l := by
      calc
        _ ≤ ∑ g : RegularGraph N d, g.weight*((N:ℝ)*(d:ℝ)^l) :=
          Finset.sum_le_sum (fun g _ => mul_le_mul_of_nonneg_left
            (traceExcess_le_total g l) g.weight_nonnegative)
        _ = _ := by rw [← Finset.sum_mul,RegularGraph.weight_normalized,one_mul]
    apply hmean.trans
    have hnat : N*d^l ≤ C*R^l := by
      calc
        _ ≤ (16*(d*(d+2)+1)*4^l)*d^l := Nat.mul_le_mul_right _ hbound
        _ = (16*(d*(d+2)+1))*(4*d)^l := by rw [mul_pow]; ring
        _ ≤ C*R^l := Nat.mul_le_mul (Nat.le_add_left _ _)
          (Nat.pow_le_pow_left (by
            dsimp [R]
            simpa using Nat.mul_le_mul_left (4*d) (show 1≤q^3 from Nat.succ_le_iff.mpr (pow_pos (by omega) _))) l)
    exact_mod_cast hnat

#print axioms traceExcess_point
#print axioms expected_traceExcess_budget
#print axioms expected_traceExcess_geometric
end Vu.DefectHighHeightTraceMean
