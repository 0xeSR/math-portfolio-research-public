import Mathlib.Tactic
import ProjectionResidual
open Finset
namespace FFCProj
noncomputable section

/-- Signed hypergeometric coefficients for the reversal of the projection
convolution. Every denominator at degrees 0 through d is nonzero. -/
def H (d k h n : ℕ) : ℝ := (-1:ℝ)^n * (k.choose n : ℝ) * (h.choose n : ℝ) / d.choose n

private lemma chooseAdvance (k n : ℕ) :
    ((n:ℝ)+1) * (k.choose (n+1) : ℝ) = ((k:ℝ)-n) * k.choose n := by
  by_cases hn : n≤k
  · have hh : (k.choose (n+1):ℝ)*((n:ℝ)+1)=(k.choose n:ℝ)*((k-n:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq k n
    rw [Nat.cast_sub hn] at hh
    linarith only [hh]
  · have h1 : k.choose (n+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : k.choose n=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1,h2]

theorem Hrec {d k h : ℕ} (hk : k≤d) (hh : h≤d) (n : ℕ) :
    ((d:ℝ)-n)*((n:ℝ)+1)*H d k h (n+1) +
    ((k:ℝ)-n)*((h:ℝ)-n)*H d k h n = 0 := by
  by_cases hn : n<d
  · have hd0 : (d.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn.le).ne'
    have hd1 : (d.choose (n+1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
    have hN : 0<(n:ℝ)+1 := by positivity
    have hN0 := hN.ne'
    have eD := chooseAdvance d n
    have eK := chooseAdvance k n
    have eH := chooseAdvance h n
    unfold H
    rw [pow_succ]
    field_simp [hd0,hd1]
    linear_combination (norm := ring_nf)
      ((-1:ℝ)^n)*(k.choose (n+1):ℝ)*(h.choose (n+1):ℝ)*((n:ℝ)+1)*eD
      - ((-1:ℝ)^n)*(h.choose (n+1):ℝ)*(d.choose (n+1):ℝ)*((n:ℝ)+1)*eK
      - ((-1:ℝ)^n)*((k:ℝ)-n)*(k.choose n:ℝ)*(d.choose (n+1):ℝ)*eH
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hn) with eq|lt
    · subst n
      by_cases ek : k=d
      · simp [ek]
      · have z := Nat.choose_eq_zero_of_lt (show k<d by omega)
        simp [H,z]
    · have h0 := Nat.choose_eq_zero_of_lt lt
      have h1 := Nat.choose_eq_zero_of_lt (show d<n+1 by omega)
      simp [H,h0,h1]

open Polynomial
noncomputable def revProj (d k h : ℕ) : ℝ[X] := ∑ n∈range (d+1),monomial n (H d k h n)

lemma coeff_revProj (d k h n : ℕ) : (revProj d k h).coeff n=H d k h n := by
  classical
  by_cases hn : n<d+1
  · simp [revProj,finset_sum_coeff,coeff_monomial,mem_range.mpr hn]
  · have z : d.choose n=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [revProj,finset_sum_coeff,coeff_monomial,hn,H,z]

def polar (a:ℝ) (f:ℝ[X]) := C a*f-X*f.derivative

lemma coeff_polar (a:ℝ) (f:ℝ[X]) (n:ℕ) : (polar a f).coeff n=(a-n)*f.coeff n := by
  cases n with
  | zero => simp [polar]
  | succ n => simp [polar,coeff_derivative]; ring

/-- Exact polynomial hypergeometric differential equation, in Euler-operator
form (d−X∂)F' + (k−X∂)(h−X∂)F = 0. -/
theorem proj_ode {d k h : ℕ} (hk : k≤d) (hh : h≤d) :
    polar d (revProj d k h).derivative + polar k (polar h (revProj d k h))=0 := by
  ext n
  simp only [coeff_add,coeff_zero,coeff_polar,coeff_derivative,coeff_revProj]
  push_cast
  linarith only [Hrec hk hh n]

#print axioms Hrec
#print axioms proj_ode
end
end FFCProj
