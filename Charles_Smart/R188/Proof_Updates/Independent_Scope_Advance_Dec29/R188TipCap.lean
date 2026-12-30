import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace R188TipCap
-- In a line-parent tile all leg coordinates lie in the centered square.
-- Any site in the strict inner triangle has both coordinates in that square.
theorem line_parent_triangle
    (s u v x y : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u+v ≤ 1/2) (hx : -s ≤ x ∧ x ≤ s)
    (hy : -s ≤ y ∧ y ≤ s) :
    -s/2 ≤ u*x+v*y ∧ u*x+v*y ≤ s/2 := by
  have h1 := mul_le_mul_of_nonneg_left hx.1 hu
  have h2 := mul_le_mul_of_nonneg_left hx.2 hu
  have h3 := mul_le_mul_of_nonneg_left hy.1 hv
  have h4 := mul_le_mul_of_nonneg_left hy.2 hv
  have h5 := mul_le_mul_of_nonneg_right h hs
  constructor <;> nlinarith

-- A strict tip witness necessarily has slope ratio R > k.
-- Once both coordinates are positive, ambient lattice divisibility bounds k.
theorem positive_tip_depth
    (c k u v R : ℝ) (hc : 0 < c) (hk : 0 ≤ k) (hR : k < R)
    (hu : 1 ≤ 2*c*u) (hv : 1 ≤ 2*c*v) (hvpos : 0 < v)
    (hstrict : u+R*v < 1/2) :
    k+1 < c := by
  have hcv : 0 < 2*c*v := by positivity
  have h1 := mul_lt_mul_of_pos_right hR hcv
  have h2 := mul_le_mul_of_nonneg_left hv hk
  have h3 := mul_lt_mul_of_pos_left hstrict (show 0 < 2*c by linarith)
  nlinarith

-- For a primitive axis, doubled lattice-coordinate discreteness excludes any
-- strict interval 0<u<1/2 whenever 2*u is an integer.
theorem primitive_axis_empty (m : ℤ) (u : ℝ) (h : (m : ℝ) = 2*u)
    (hlo : 0 < u) (hhi : u < 1/2) : False := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1 : (m : ℝ) < 1 := by linarith
  exact (not_lt_of_ge (Int.add_one_le_iff.mpr (by exact_mod_cast hm0))) (by exact_mod_cast hm1)
-- All-level junction exclusion, including the formerly untreated k=0.
theorem junction_support_near (u v R K : ℝ)
    (hR0 : 1 ≤ R) (hR1 : R ≤ 2) (h1 : 1/3 ≤ u+v)
    (h2 : 1/2 ≤ u+2*v) (hK : K ≤ 1/3+(R-1)/6) :
    K ≤ u+R*v := by
  have hA := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2-R by linarith)
  have hB := mul_le_mul_of_nonneg_left h2 (show 0 ≤ R-1 by linarith)
  nlinarith
theorem junction_support_far (u v R K : ℝ)
    (hR : 2 ≤ R) (hv : 0 ≤ v) (h2 : 1/2 ≤ u+2*v)
    (hK : K ≤ 1/2) : K ≤ u+R*v := by
  have hA := mul_le_mul_of_nonneg_right hR hv
  linarith
theorem descartes_sum_lower (a b c d t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : d = a+b+c+t) (hsq : t^2 = 4*(a*b+b*c+c*a)) :
    d ≤ 3*(a+b+c) := by
  have h1 : 0 ≤ a+b+c := by linarith
  have h2 : t^2 ≤ (2*(a+b+c))^2 := by
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c,
      mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg hc ha]
  have h3 : t ≤ 2*(a+b+c) := by
    by_contra hn
    have hp : 0 < t-2*(a+b+c) := sub_pos.mpr (lt_of_not_ge hn)
    have hq : 0 < t+2*(a+b+c) := by linarith
    have hpq := mul_pos hp hq
    nlinarith
  linarith
#print axioms junction_support_near
#print axioms junction_support_far
#print axioms descartes_sum_lower
#print axioms line_parent_triangle
#print axioms positive_tip_depth
#print axioms primitive_axis_empty
end R188TipCap
