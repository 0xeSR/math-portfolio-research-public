import FiniteLadder

/-! Q7 with a fixed bound on average slimness and linearly growing
error. Both the distances and the slimness radii use the same scale. -/
namespace Gilbert.ScaledLadder
open Gilbert.Ladder Gilbert.FiniteLadder Finset

lemma scale_fp {V : Type*} (t : V → V → ℝ) (s : ℝ) (hs : 0 ≤ s) (x y z w : V) :
    fp (fun i j => s * t i j) x y z w = s * fp t x y z w := by
  unfold fp
  simp only [← mul_div_assoc,mul_sub,mul_max_of_nonneg _ _ hs,mul_min_of_nonneg _ _ hs,mul_add]

lemma scale_err {V : Type*} [Fintype V] (d t : V → V → ℝ) (s : ℝ) (hs : 0 < s) :
    avgErr (fun i j => s*d i j) t = s * avgErr d (fun i j => s⁻¹ * t i j) := by
  unfold avgErr
  rw [← mul_div_assoc]
  simp only [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  conv_rhs => lhs; rw [← abs_of_pos hs]
  rw [← abs_mul,mul_sub,mul_inv_cancel_left₀ hs.ne']

lemma scale_bounds (s e m n : ℝ) (p : 0 < m) (h : 1 ≤ n) (card : m = 2*n+2)
    (a : s / m^3 ≤ 24 * n / m^3) (b : 4*n/m^2 ≤ e) :
    m^2*s/m^3 ≤ 12 ∧ m ≤ m^2 * e := by
  have le := (div_le_div_iff_of_pos_right (show 0 < m^3 by positivity)).mp a
  have g := (div_le_iff₀ (show 0 < m^2 by positivity)).mp b
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (show s ≤ 12*m by linarith) (sq_nonneg m)]
  · linarith

/-- For n = 2N + 2 marked points and edge scale n², the average
slimness is at most 12 and every zero-defect fit has mean error at least n. -/
theorem bounded_slim_linear_error (N : ℕ) (h : 1 ≤ N)
    (T : ∀ i j k : Idx N, Triangle i j k) (t : Idx N → Idx N → ℝ)
    (tree : ∀ x y z w, fp t x y z w = 0) :
    let n := (Fintype.card (Idx N) : ℝ)
    (∑ i, ∑ j, ∑ k, n^2 * (slim (T i j k) : ℝ)) / n^3 ≤ 12 ∧
      n ≤ avgErr (fun i j => n^2 * metric i j) t := by
  let n := (Fintype.card (Idx N) : ℝ)
  have p : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have pos : 0 < n^2 := by positivity
  obtain ⟨_,_,_,card,_,res⟩ := finite_obstruction N h
  have f : ∀ x y z w, fp (fun i j => (n^2)⁻¹ * t i j) x y z w = 0 := by
    intro x y z w
    rw [scale_fp _ _ (by positivity),tree,mul_zero]
  obtain ⟨a,b,_⟩ := res T _ f
  dsimp only
  simp only [← mul_sum]
  rw [scale_err _ _ _ pos]
  exact scale_bounds _ _ n N p (by exact_mod_cast h) (by unfold n; exact_mod_cast card) a b

end Gilbert.ScaledLadder
#print axioms Gilbert.ScaledLadder.bounded_slim_linear_error
