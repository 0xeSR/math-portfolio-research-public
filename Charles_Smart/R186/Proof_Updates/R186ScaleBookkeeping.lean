import Std
namespace R186ScaleBookkeeping
open Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 0
/-- Every finite-depth test in the final bootstrap has an earlier, valid scale. -/
theorem test_index (m m0 mstar ell K j k : Nat)
    (hm : m0 < m) (hgap : mstar + ell + K + 2 ≤ m0)
    (hj : m - ell ≤ j) (hjm : j ≤ m) (hk : 1 ≤ k) (hK : k ≤ K) :
    mstar ≤ j-k ∧ j-k < m := by omega
/-- The positive-part exponent in T changes only by the depth of the test. -/
theorem decay_depth (m m0 ell j k : Nat)
    (hj : m-ell ≤ j) (_hjm : j ≤ m) :
    (m-m0) - ((j-k)-m0) ≤ ell+k := by omega
/-- An integer microscopic grid center is obtained by multiplying a triadic
    center numerator by 3^(j-k). -/
theorem triadic_center (j k : Nat) (h : k ≤ j) (z : Nat) :
    3^k * (z * 3^(j-k)) = z * 3^j := by
  rw [Nat.mul_left_comm, ← Nat.pow_add]
  have e : k + (j-k) = j := by omega
  rw [e]
/-- The power in the Markov/union bound is at least d/4 at γ≤1/8. -/
theorem stage_exponent (d gamma : Rat) (hd : 0 ≤ d)
    (hg : gamma ≤ 1/8) : d/2 - 2*d*gamma ≥ d/4 := by
  have h : 2*gamma ≤ 1/4 := by grind
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left h hd
  grind
/-- Integer-rounded affine change only needs a uniform norm perturbation,
    so its effective condition-ratio bound is at most 3. -/
theorem rounded_ratio_bound (t lo hi : Rat) (ht : 0 < t)
    (hl : 3*t ≤ 4*lo) (hh : 4*hi ≤ 5*t) (hn : 0 ≤ hi) :
    hi*hi ≤ 3*(lo*lo) := by
  have hpos : 0 ≤ lo := by grind
  have h1 : hi ≤ 2*lo := by grind
  have h2 : 3*hi ≤ 5*lo := by grind
  have h3 : 3*hi*hi ≤ 5*lo*hi := by
    have h := OrderedRing.mul_le_mul_of_nonneg_right h2 hn
    grind
  have h4 : 3*lo*hi ≤ 5*lo*lo := by
    have h := OrderedRing.mul_le_mul_of_nonneg_left h2 hpos
    grind
  have h5 : 0 ≤ lo*lo := OrderedRing.mul_nonneg hpos hpos
  grind
/-- The tail exponent q/(1+δ) is strictly larger than p. -/
theorem tail_margin (d p gamma : Rat) (hd : 0 < d) (hp : 0 ≤ p)
    (hpd : p < d) (_hg0 : 0 ≤ gamma) (hg : gamma ≤ 1/8) :
    p * (32*d + gamma*(d-p)) < ((d+p)/2) * (32*d) := by
  have hdp : 0 ≤ d-p := by grind
  have h1 : p*gamma ≤ d/8 := by
    have h := OrderedRing.mul_le_mul_of_nonneg_left hg hp
    grind
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 hdp
  have h3 : 0 < d*(d-p) := OrderedRing.mul_pos hd (by grind)
  grind
#print axioms test_index
#print axioms decay_depth
#print axioms triadic_center
#print axioms stage_exponent
#print axioms rounded_ratio_bound
#print axioms tail_margin
end R186ScaleBookkeeping
