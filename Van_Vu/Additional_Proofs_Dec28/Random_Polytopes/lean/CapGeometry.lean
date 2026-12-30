import Mathlib.Basic.Real.Basic

/-! Algebraic parts of the cap arguments. Functionals in the first two
lemmas have origin at the tested point, with domain K containing zero. -/
namespace Vu

variable {X : Type}
structure Chart (K : Set X) where
  scale : ℝ → X → X
  closed : ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → scale t y ∈ K

def Radial {K : Set X} (C : Chart K) (u : X → ℝ) : Prop :=
  ∀ t y, u (C.scale t y) = t * u y

def Patch (K : Set X) (u p : X → ℝ) : Prop :=
  ∀ y ∈ K, u y ≤ 3 → -(1/4) ≤ p y - u y ∧ p y - u y ≤ 1/4

/-- Evaluate the perturbation on the radial segment, proving it lies in P. -/
theorem in_polar {K : Set X} (C : Chart K) (u p : X → ℝ)
    (hu : Radial C u) (hp : Radial C p)
    (bound : ∀ y ∈ K, -1 ≤ u y) (e : Patch K u p) :
    ∀ y ∈ K, -2 ≤ p y := by
  intro y hy
  by_cases h : u y ≤ 3
  · have := e y hy h
    have := bound y hy
    grind
  have hpos : 0 < u y := by grind
  let t := 3 / u y
  have ht : 0 ≤ t := div_nonneg (by grind) hpos.le
  have ht' : t ≤ 1 := (div_le_iff₀ hpos).2 (by grind)
  have hv : u (C.scale t y) = 3 := by rw [hu]; exact div_mul_cancel₀ _ hpos.ne'
  have hh := (e _ (C.closed y hy t ht ht') hv.le).1
  rw [hv, hp] at hh
  by_contra! hn
  have := mul_nonpos_of_nonneg_of_nonpos ht (show p y ≤ 0 by grind)
  grind

/-- A shared slope patch forces every point in the other normalized cap
into the first cap enlarged to level two. -/
theorem shared_patch {K : Set X} (C : Chart K) (u v p : X → ℝ)
    (hu : Radial C u) (hp : Radial C p)
    (ei : Patch K u p) (ej : Patch K v p) :
    ∀ y ∈ K, v y ≤ 1 → u y ≤ 2 := by
  intro y hy hv
  have hpy := (ej y hy (by grind)).2
  by_contra! hn
  have hpos : 0 < u y := by grind
  let t := 2 / u y
  have ht : 0 ≤ t := div_nonneg (by grind) hpos.le
  have ht' : t ≤ 1 := (div_le_iff₀ hpos).2 (by grind)
  have ha : u (C.scale t y) = 2 := by rw [hu]; exact div_mul_cancel₀ _ hpos.ne'
  have hh := (ei _ (C.closed y hy t ht ht') (by grind)).1
  rw [ha, hp] at hh
  have hw := mul_le_mul_of_nonneg_left (show p y ≤ 5/4 by grind) ht
  grind

/-- If the affine height above the supporting plane is nonnegative,
reflection through a point of the cap keeps the core in the doubled cap. -/
theorem core_in_double (K : Set X) (height : X → ℝ)
    (reflect : X → X → X)
    (ha : ∀ x y, height y + height (reflect x y) = 2 * height x)
    (hn : ∀ y ∈ K, 0 ≤ height y) (x : X) (h : ℝ) (hx : height x ≤ h) :
    ∀ y : X, reflect x y ∈ K → height y ≤ 2*h := by
  intro y hy
  have := ha x y
  have := hn _ hy
  grind

/-- Width in any fixed affine coordinate at most doubles. -/
theorem width_double (K : Set X) (mid : X → X → X)
    (height coord : X → ℝ)
    (hc : ∀ a ∈ K, ∀ b ∈ K, mid a b ∈ K)
    (ha : ∀ x y, 2 * height (mid x y) = height x + height y)
    (hb : ∀ x y, 2 * coord (mid x y) = coord x + coord y)
    (p : X) (hp : p ∈ K) (ht : height p = 0) (h width : ℝ)
    (bound : ∀ x ∈ K, ∀ y ∈ K, height x ≤ h → height y ≤ h →
      coord x - coord y ≤ width) :
    ∀ x ∈ K, ∀ y ∈ K, height x ≤ 2*h → height y ≤ 2*h →
      coord x - coord y ≤ 2*width := by
  intro x hx y hy h1 h2
  have := ha p x
  have := ha p y
  have := hb p x
  have := hb p y
  have := bound _ (hc p hp x hx) _ (hc p hp y hy) (by grind) (by grind)
  grind
end Vu
#print axioms Vu.in_polar
#print axioms Vu.shared_patch
#print axioms Vu.core_in_double
#print axioms Vu.width_double
