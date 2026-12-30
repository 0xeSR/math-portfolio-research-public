import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace PLCore

-- Normalized scalar consequences of the two one-dimensional branches.
theorem same_side_GD (a b s k : ℝ) (_ha : 0≤a) (hb : 0≤b)
    (h : b ≤ (1-s*k)*a) : b^2 ≤ (1-s*k)^2*a^2 := by
  have h0 : 0 ≤ (1-s*k)*a := le_trans hb h
  have h1 := mul_nonneg (sub_nonneg.mpr h) (add_nonneg h0 hb)
  nlinarith

theorem overshoot_GD (a g p s : ℝ) (ha : 0≤a) (_hg : 0≤g)
    (hp : 0≤p) (hs : 1≤s) (hga : g≤a) (hpg : p≤(s-1)*g) :
    p^2 ≤ (s-1)^2*a^2 := by
  have h := mul_le_mul_of_nonneg_left hga (sub_nonneg.mpr hs)
  have h2 : p≤(s-1)*a := le_trans hpg h
  have h3 := mul_nonneg (sub_nonneg.mpr h2) (add_nonneg (mul_nonneg (sub_nonneg.mpr hs) ha) hp)
  nlinarith

theorem same_side_PGD (b d C μ : ℝ) (hb : 0<b) (hd : 0≤d) (hμ : 0<μ)
    (h : μ*b ≤ C*d) : 0<C := by
  by_contra hn
  have h1 : C*d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hd
  have h2 := mul_pos hμ hb
  linarith

theorem PGD_overshoot_quadratic (p t s : ℝ) (hp : 0≤p) (hpt : p≤t)
    (hs : 1≤s) (hu : s≤2) :
    -(2-s)*p^2+2*t*p ≤ s*t^2 := by
  have ht : 0≤t := le_trans hp hpt
  have h1 : 0≤s*t-(2-s)*p := by
    have ha := mul_nonneg (sub_nonneg.mpr hs) ht
    have hb := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hpt)
    nlinarith
  have h2 := mul_nonneg (sub_nonneg.mpr hpt) h1
  nlinarith

theorem step_length_bounds (U V s : ℝ) (_hu : 0≤U) (hv : 0≤V) (hs : 1≤s)
    (h : (U-V)*(U-s*V)≤0) : V≤U ∧ U≤s*V := by
  have h0 : V≤s*V := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) hv]
  constructor
  · by_contra hn
    have h1 : U-V<0 := sub_neg.mpr (lt_of_not_ge hn)
    have h2 : U-s*V<0 := by linarith
    exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg h1 h2)
  · by_contra hn
    have h1 : 0<U-s*V := sub_pos.mpr (lt_of_not_ge hn)
    have h2 : 0<U-V := by linarith
    exact (not_lt_of_ge h) (mul_pos h2 h1)

-- Exact normalized q(s)-q(r) factorization and nonnegative factors.
theorem master_quadratic_identity (s r : ℝ) :
    s*(s-1)^2-((s-2)*r^2+2*r-s) =
      (s-r)*(2-(2-s)*(s+r)) := by ring

theorem master_quadratic_upper (s r : ℝ) (_hs : 1≤s) (hu : s≤2) (_hr : 1≤r) (hru : r≤s) :
    (s-2)*r^2+2*r-s ≤ s*(s-1)^2 := by
  have h1 : 0 ≤ 2-(2-s)*(s+r) := by
    have h2 := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hru)
    nlinarith [sq_nonneg (s-1)]
  have h3 := mul_nonneg (sub_nonneg.mpr hru) h1
  linarith [master_quadratic_identity s r]

theorem simple_envelope (F E Emax a : ℝ) (ha : 0≤a) (hau : a<1)
    (hE : E≤Emax) (h : F≤E+a^2*(1-E)) :
    F≤1-(1-a^2)*(1-Emax) := by
  have hs : 0≤1-a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hau)) (add_nonneg zero_le_one ha)]
  have h1 := mul_nonneg hs (sub_nonneg.mpr hE)
  nlinarith

theorem switch_equality_example :
    (1/10:ℝ)+(1-1/10)*(9/10)^2 ≥ 1/10+1/10 := by norm_num

noncomputable def C (s k : ℝ) := (s-k*(s-1)/2)*(1-k)
noncomputable def p (s k : ℝ) := s^2-(2-3*k/2+k^2/2)*s-k*(1-k)/2
noncomputable def middle (s k : ℝ) := 1-s*k*(3-s-k)-k*(s-1)*(1-k)^2/2

theorem coefficient_identity (s k : ℝ) : s*(s-1)-C s k = p s k := by unfold C p; ring
theorem middle_identity (s k : ℝ) : C s k-(s-1)+k*p s k=middle s k := by unfold C p middle; ring
theorem large_identity (s k : ℝ) : C s k-(s-1)+p s k=(s-1)^2 := by unfold C p; ring
theorem p_at_one (k : ℝ) : p 1 k=k-1 := by unfold p; ring
theorem p_at_old (k : ℝ) : p (2-k) k=k*(1-k)^2/2 := by unfold p; ring
theorem p_increasing (s t k : ℝ) (hs : 1≤s) (ht : s<t) (hk : 0<k) (hku : k<1) :
    p s k<p t k := by
  have hb : 0<s+t-(2-3*k/2+k^2/2) := by
    have h1 := mul_pos hk (sub_pos.mpr hku)
    nlinarith
  have hr := mul_pos (sub_pos.mpr ht) hb
  unfold p
  nlinarith

theorem middle_bound (F G U s k : ℝ) (_hF : 0≤F) (_hk : 0≤k)
    (hG : k*F≤G) (_hGu : G≤F) (hp : p s k≤0)
    (hU : U≤(C s k-(s-1))*F+p s k*G) : U≤middle s k*F := by
  have hm := mul_nonneg (neg_nonneg.mpr hp) (sub_nonneg.mpr hG)
  have he : (C s k-(s-1))*F+p s k*(k*F)=middle s k*F := by
    rw [← middle_identity]; ring
  nlinarith

theorem large_bound (F G U s k : ℝ) (hG : G≤F) (hp : 0≤p s k)
    (hU : U≤(C s k-(s-1))*F+p s k*G) : U≤(s-1)^2*F := by
  have hm := mul_nonneg hp (sub_nonneg.mpr hG)
  have he : (C s k-(s-1))*F+p s k*F=(s-1)^2*F := by
    rw [← large_identity s k]; ring
  nlinarith

theorem strict_middle_gain (s k : ℝ) (hs : 1<s) (hk : 0<k) (hku : k<1) :
    middle s k<1-s*k*(3-s-k) := by
  have h := mul_pos (mul_pos hk (sub_pos.mpr hs)) (sq_pos_of_pos (sub_pos.mpr hku))
  unfold middle
  nlinarith

#print axioms same_side_GD
#print axioms overshoot_GD
#print axioms same_side_PGD
#print axioms PGD_overshoot_quadratic
#print axioms step_length_bounds
#print axioms master_quadratic_identity
#print axioms master_quadratic_upper
#print axioms simple_envelope
#print axioms switch_equality_example
#print axioms coefficient_identity
#print axioms middle_identity
#print axioms large_identity
#print axioms p_at_one
#print axioms p_at_old
#print axioms p_increasing
#print axioms middle_bound
#print axioms large_bound
#print axioms strict_middle_gain
end PLCore
