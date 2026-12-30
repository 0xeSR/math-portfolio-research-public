import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Common

namespace R192Wall

def root (a s : ℝ) : ℝ := a - s
def energy (s : ℝ) : ℝ := s - 1

lemma wall_parameters (a s : ℝ) (ha : 0 < a) (hs : 0 < s)
    (hsq : s^2 = 1+a^2) :
    -1 < root a s ∧ root a s < 0 ∧ 0 < energy s ∧ energy s < a := by
  have hsa : a < s := by
    by_contra h
    have ht := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (add_nonneg ha.le hs.le)
    nlinarith
  have hs1 : 1 < s := by
    by_contra h
    have ht := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (add_nonneg zero_le_one hs.le)
    nlinarith [sq_pos_of_pos ha]
  have hsa1 : s < a + 1 := by
    by_contra h
    have ht := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (show 0 ≤ s + (a+1) by linarith)
    nlinarith
  unfold root energy
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma even_coefficient (a s z : ℝ) :
    -(z + root a s*z) + a*z = energy s*z := by
  unfold root energy
  ring

lemma odd_coefficient (a s z : ℝ) (hsq : s^2 = 1+a^2) :
    -(z + root a s*z) - a*(root a s*z) = energy s*(root a s*z) := by
  unfold root energy
  have hz := congrArg (fun x : ℝ => x*z) hsq
  nlinarith

def amp (a s : ℝ) (n : ℕ) : ℝ := (root a s)^((n+1)/2)
def potential (a : ℝ) (n : ℕ) : ℝ := if n%2 = 0 then a else -a

lemma amp_even (a s : ℝ) (k : ℕ) :
    amp a s (2*k) = (root a s)^k := by
  unfold amp
  congr 1
  omega

lemma amp_odd (a s : ℝ) (k : ℕ) :
    amp a s (2*k+1) = (root a s)^(k+1) := by
  unfold amp
  congr 1
  omega

lemma pot_even (a : ℝ) (k : ℕ) :
    potential a (2*k) = a := by simp [potential]

lemma pot_odd (a : ℝ) (k : ℕ) :
    potential a (2*k+1) = -a := by
  simp [potential]

/-- The exact half-line recurrence with reflected boundary at the two adjacent +a sites. -/
theorem reflected_wall (a s : ℝ) (hsq : s^2 = 1+a^2) (n : ℕ) :
    -(amp a s (n-1) + amp a s (n+1)) + potential a n * amp a s n =
      energy s * amp a s n := by
  by_cases hn : n%2 = 0
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, n=2*k := ⟨n/2, by omega⟩
    subst n
    cases k with
    | zero =>
      change -(amp a s 0 + amp a s 1) + potential a 0 * amp a s 0 = energy s * amp a s 0
      have h0 : amp a s 0 = 1 := by simp [amp]
      have h1 : amp a s 1 = root a s := by simp [amp]
      rw [h0,h1,show potential a 0 = a by simp [potential]]
      simpa using even_coefficient a s 1
    | succ k =>
      have h : 2*(k+1)-1 = 2*k+1 := by omega
      rw [show 2*k.succ = 2*(k+1) by rfl,h,amp_odd,amp_odd,pot_even,amp_even,pow_succ]
      -- Both even-neighbor terms have powers k+1 and k+2.
      simp only [pow_succ]
      unfold root energy
      ring
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, n=2*k+1 := ⟨n/2, by omega⟩
    subst n
    rw [show 2*k+1-1 = 2*k by omega, show 2*k+1+1 = 2*(k+1) by omega]
    rw [amp_even,amp_even,amp_odd,pot_odd]
    simp only [pow_succ]
    convert odd_coefficient a s ((root a s)^k) hsq using 1 <;> ring

/-- Scalar optimization behind the uniform free-resolvent atom bound. -/
theorem norm_mass_optimization (C d t : ℝ) (ht : 0 < t) (hd : d=t) :
    (C/t)*(d^2+t^2) = 2*C*t := by
  subst d
  have hne : t ≠ 0 := ne_of_gt ht
  field_simp
  ring

end R192Wall
#print axioms R192Wall.wall_parameters
#print axioms R192Wall.reflected_wall
#print axioms R192Wall.norm_mass_optimization
