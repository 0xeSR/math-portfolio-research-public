import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace DittertCore

noncomputable def phi2 (a b c d : ℝ) := (a+b)*(c+d)+(a+c)*(b+d)-(a*d+b*c)
theorem phi2_identity (a b c d : ℝ) : phi2 a b c d =
    ((a+b+c+d)^2-(a^2+b^2+c^2+d^2))/2 := by unfold phi2; ring

theorem phi2_bound (a b c d : ℝ) (h : a+b+c+d=2) : phi2 a b c d≤3/2 := by
  rw [phi2_identity,h]
  nlinarith [sq_nonneg (a-1/2),sq_nonneg (b-1/2),sq_nonneg (c-1/2),sq_nonneg (d-1/2)]

theorem phi2_equality (a b c d : ℝ) (h : a+b+c+d=2) :
    phi2 a b c d=3/2 ↔ a=1/2 ∧ b=1/2 ∧ c=1/2 ∧ d=1/2 := by
  constructor
  · intro he
    rw [phi2_identity,h] at he
    have h0 : (a-1/2)^2+(b-1/2)^2+(c-1/2)^2+(d-1/2)^2=0 := by nlinarith
    have ha : (a-1/2)^2=0 := by nlinarith [sq_nonneg (a-1/2),sq_nonneg (b-1/2),sq_nonneg (c-1/2),sq_nonneg (d-1/2)]
    have hb : (b-1/2)^2=0 := by nlinarith [sq_nonneg (a-1/2),sq_nonneg (b-1/2),sq_nonneg (c-1/2),sq_nonneg (d-1/2)]
    have hc : (c-1/2)^2=0 := by nlinarith [sq_nonneg (a-1/2),sq_nonneg (b-1/2),sq_nonneg (c-1/2),sq_nonneg (d-1/2)]
    have hd : (d-1/2)^2=0 := by nlinarith [sq_nonneg (a-1/2),sq_nonneg (b-1/2),sq_nonneg (c-1/2),sq_nonneg (d-1/2)]
    rw [pow_two,mul_eq_zero] at ha
    have hza := ha.elim id id
    rw [pow_two,mul_eq_zero] at hb
    have hzb := hb.elim id id
    rw [pow_two,mul_eq_zero] at hc
    have hzc := hc.elim id id
    rw [pow_two,mul_eq_zero] at hd
    have hzd := hd.elim id id
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [phi2]

theorem deficit_bound (R C P γ : ℝ) (hR : R≤1) (hC : C≤1) (hP : 0<P)
    (h : 2-γ≤R+C-P) : 0≤2-R-C ∧ 2-R-C<γ ∧ P≤γ-(2-R-C) := by
  constructor
  · linarith
  constructor <;> linarith

theorem eigenvalue_numerator_identity (ρ σ γ : ℝ) :
    (1-ρ)*(1-σ)-(1-γ+σ)*(1-γ+ρ)=(2-γ)*(γ-(ρ+σ)) := by ring

theorem denominator_lower (ρ σ : ℝ) (hρ : 0≤ρ) (hσ : 0≤σ) :
    1-(ρ+σ)≤(1-ρ)*(1-σ) := by nlinarith [mul_nonneg hρ hσ]

theorem gap_numerator_upper (ρ σ P γ : ℝ) (hρ : 0≤ρ) (hσ : 0≤σ)
    (hγ : γ<1) (hP : P≤γ-(ρ+σ)) :
    (1-ρ)*(1-σ)-(1-ρ-P)*(1-σ-P)≤(2-γ)*(γ-(ρ+σ)) := by
  have h1 : 1-γ+σ≤1-ρ-P := by linarith
  have h2 : 1-γ+ρ≤1-σ-P := by linarith
  have hx : 0≤1-γ+σ := by linarith
  have hy : 0≤1-γ+ρ := by linarith
  have hprod := mul_le_mul h1 h2 hy (le_trans hx h1)
  linarith [eigenvalue_numerator_identity ρ σ γ]

theorem gap_ratio_upper (d γ : ℝ) (hd : 0≤d) (hγ : γ<1) (h : d<γ) :
    (γ-d)/(1-d)≤γ := by
  have hp : 0<1-d := by linarith
  apply (div_le_iff₀ hp).mpr
  nlinarith [mul_nonneg hd (sub_nonneg.mpr (le_of_lt hγ))]

theorem leakage_pointwise (q : ℝ) (hq : 0≤q) (hqu : q≤1) :
    min q (1-q)≤2*q*(1-q) := by
  by_cases h : q≤1-q
  · rw [min_eq_left h]
    nlinarith [mul_nonneg hq (sub_nonneg.mpr h)]
  · have h' : 1-q≤q := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right h']
    nlinarith [mul_nonneg (sub_nonneg.mpr hqu) (sub_nonneg.mpr h')]

theorem covariance_cap (a b : ℝ) (ha : 0≤a) (hab : a≤b) (_hb : b≤1) :
    a*(1-b)≤1/4 := by
  nlinarith [sq_nonneg (a-1/2),mul_nonneg ha (sub_nonneg.mpr hab)]

theorem two_jump_nonnegative (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    a^2+b^2≤(a+b)^2 := by nlinarith [mul_nonneg ha hb]

theorem Hall_averaging (rI cJ rUminus cVminus S X Y : ℝ)
    (h1 : rI≤S+cVminus+Y) (h2 : cJ≤S+rUminus+X) :
    (rI-rUminus+cJ-cVminus-X-Y)/2≤S := by linarith

theorem variance_gap (V E S g : ℝ) (hE : 0<E) (hg : 0≤g) (hV : V≤S*E/4)
    (h : E≤g*V) : 4≤g*S := by
  have hp := mul_nonneg hg (sub_nonneg.mpr hV)
  have h1 : E≤g*S*E/4 := by nlinarith
  by_contra hn
  have h2 := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hE
  nlinarith

-- Exact rational n=12 anchors, including rational square-root upper bounds.
theorem gamma12_exact : (479001600:ℚ)/8916100448256=1925/35831808 := by norm_num
theorem sqrt_gamma12_upper : (366481/50000000:ℚ)^2≥1925/35831808 := by norm_num
theorem sqrt_6gamma12_upper : (897691/50000000:ℚ)^2≥6*(1925/35831808) := by norm_num
theorem sqrt_216gamma12_upper : (10772287/100000000:ℚ)^2≥216*(1925/35831808) := by norm_num
theorem norm_constant_anchor :
    (1/(1-(1925/35831808:ℚ)))/(1/2-2*(366481/50000000)/3)<9/4 := by norm_num
theorem half_cut_anchor : (9/16:ℚ)*12*(1925/35831808)<1/4 := by norm_num
theorem T_size_anchor : (1/12:ℚ)*(1+3/2*(366481/50000000))+3/2*(897691/50000000)<1 := by norm_num
theorem hall_loss_anchor : (1/2:ℚ)*(1+3/2*(366481/50000000))+3*(10772287/100000000)<83/100 := by norm_num
theorem permanent_split_anchor : (1-83/1200:ℚ)^12>(11/12)^11 := by norm_num
theorem w_anchor : (1/2:ℚ)*(1-3/2*(366481/50000000))>9/20 := by norm_num
theorem gap_anchor : 2*12^3*(1925/35831808:ℚ)<9/5 := by norm_num

#print axioms phi2_identity
#print axioms phi2_bound
#print axioms phi2_equality
#print axioms deficit_bound
#print axioms eigenvalue_numerator_identity
#print axioms denominator_lower
#print axioms gap_numerator_upper
#print axioms gap_ratio_upper
#print axioms leakage_pointwise
#print axioms covariance_cap
#print axioms two_jump_nonnegative
#print axioms Hall_averaging
#print axioms variance_gap
#print axioms gamma12_exact
#print axioms sqrt_gamma12_upper
#print axioms sqrt_6gamma12_upper
#print axioms sqrt_216gamma12_upper
#print axioms norm_constant_anchor
#print axioms half_cut_anchor
#print axioms T_size_anchor
#print axioms hall_loss_anchor
#print axioms permanent_split_anchor
#print axioms w_anchor
#print axioms gap_anchor
end DittertCore
