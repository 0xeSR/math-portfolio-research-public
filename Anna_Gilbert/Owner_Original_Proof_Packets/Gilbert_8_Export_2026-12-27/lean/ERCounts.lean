import ERGeometry
/-! Work with the raw bit distribution. Only a lower estimate for
close pairs and an upper estimate for connected pairs are needed. -/
namespace Gilbert.ERCounts
open Gilbert.ERLaw Gilbert.ERTransfer Gilbert.ERGeometry Gilbert.GiantLimit
open Filter Finset Real
open scoped Classical

def Raw (lam : ℝ) (E : ∀ n, SampleSpace n → Prop) :=
  ∀ ξ : ℝ, 0 < ξ → ∀ᶠ n in atTop,
    (∑ b : SampleSpace n, if ¬ E n b then weight lam b else 0) < ξ

lemma push {lam : ℝ} {E : ∀ n, SampleSpace n → Prop} {P : ℕ → Sample → Prop}
    (h : Raw lam E) (transfer : ∀ n, 0 < n → ∀ b, E n b → P n (giant b)) :
    Whp (law lam) P := by
  intro ξ a
  filter_upwards [h ξ a,eventually_ge_atTop (1:ℕ)] with n t k
  apply lt_of_le_of_lt _ t
  unfold law
  simp only
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  by_cases e : E n b
  · simp [mem_image_of_mem giant (mem_univ b),transfer n k b e,e]
  · by_cases g : P n (giant b)
    · simpa [mem_image_of_mem giant (mem_univ b),g,e] using ERLaw.nn lam b
    · simp [e,g]

def Counts (u α ε δ : ℝ) (n : ℕ) (b : SampleSpace n) :=
  (α-δ)*(n:ℝ)^2 ≤ (ERGeometry.close (graph b) (ERTransfer.radius u ε n)).card ∧
  ((pairs (graph b)).card : ℝ) ≤ (α+δ)*(n:ℝ)^2

theorem effects {lam α ε δ : ℝ} (hd : δ ≤ α/2)
    (h : Raw lam (Counts (log lam) α ε δ)) :
    Whp (law lam) (fun n s => α/2*n ≤ (s.N:ℝ) ∧ fraction (log lam) ε n s ≤ 2*δ) := by
  apply push h
  intro n k b
  rintro ⟨p,q⟩
  have l := far_bound b k (log lam) ε
  have m : ((pairs (graph b)).card : ℝ) ≤ (n:ℝ)*(giant b).N := by
    exact_mod_cast large b k
  have nz : 0 < (n:ℝ) := by exact_mod_cast k
  have nn : 0 ≤ far (log lam) ε n (giant b) := by unfold far; positivity
  have h : α/2 ≤ α-δ := by linarith
  constructor
  · apply (mul_le_mul_iff_right₀ nz).mp
    nlinarith only [p,l,m,nn,mul_le_mul_of_nonneg_right h (sq_nonneg (n:ℝ))]
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [p,q,l]

end Gilbert.ERCounts
#print axioms Gilbert.ERCounts.effects
