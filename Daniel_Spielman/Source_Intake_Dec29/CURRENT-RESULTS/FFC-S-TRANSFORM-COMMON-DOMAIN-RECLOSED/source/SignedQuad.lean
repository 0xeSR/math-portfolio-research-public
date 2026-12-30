import Mathlib.Tactic
namespace SignedQuad
/-- Monic quadratic x²−2mx+b, with coefficientwise finite free product. -/
structure Q where
  m : ℝ
  b : ℝ
def poly (p : Q) (x : ℝ) := x^2 - 2*p.m*x + p.b
def conv (p q : Q) : Q := ⟨p.m*q.m,p.b*q.b⟩
def Good (p : Q) : Prop := 0 ≤ p.m ∧ |p.b| ≤ p.m^2

theorem closed {p q : Q} (hp : Good p) (hq : Good q) : Good (conv p q) := by
  refine ⟨mul_nonneg hp.1 hq.1, ?_⟩
  change |p.b * q.b| ≤ (p.m * q.m)^2
  rw [abs_mul, mul_pow]
  exact mul_le_mul hp.2 hq.2 (abs_nonneg _) (sq_nonneg _)

theorem sharp (p : Q) (h : ∃ x, poly (conv p p) x = 0) : |p.b| ≤ p.m^2 := by
  obtain ⟨x,h⟩ := h
  change x^2-2*(p.m*p.m)*x+p.b*p.b=0 at h
  apply abs_le.mpr
  constructor <;> by_contra! bad
  · nlinarith [sq_nonneg (x-p.m^2), mul_pos (by linarith : 0 < -p.b-p.m^2) (by nlinarith [sq_nonneg p.m] : 0 < -p.b+p.m^2)]
  · nlinarith [sq_nonneg (x-p.m^2), mul_pos (by linarith : 0 < p.b-p.m^2) (by nlinarith [sq_nonneg p.m] : 0 < p.b+p.m^2)]

def D (p : Q) (t : ℝ) := ((1-t)*p.m)^2 + 4*t*(p.m^2-p.b)
noncomputable def R (p : Q) (t : ℝ) := ((1+t)*p.m + Real.sqrt (D p t))/2
def aux (p : Q) (t x : ℝ) := x^2-(1+t)*p.m*x+t*p.b
private theorem dlow {p : Q} (hp : Good p) {t : ℝ} (ht : 0 < t) :
    ((1-t)*p.m)^2 ≤ D p t := by
  have hb := (abs_le.mp hp.2).2
  unfold D
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hb)]

theorem root_aux {p : Q} (hp : Good p) {t : ℝ} (ht : 0 < t) : aux p t (R p t) = 0 := by
  have h := Real.sq_sqrt ((sq_nonneg _).trans (dlow hp ht))
  unfold aux R
  unfold D at h ⊢
  linear_combination h/4

theorem left_bound {p : Q} (hp : Good p) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : p.m ≤ R p t := by
  have h := Real.sqrt_le_sqrt (dlow hp ht)
  rw [Real.sqrt_sq (mul_nonneg (sub_nonneg.mpr ht') hp.1)] at h
  unfold R
  linarith

theorem compare {p : Q} {t y : ℝ} (hy : (1+t)*p.m ≤ 2*y) (he : 0≤aux p t y) :
    R p t ≤ y := by
  have hf : D p t ≤ (2*y-(1+t)*p.m)^2 := by unfold D; unfold aux at he; nlinarith
  have h := Real.sqrt_le_sqrt hf
  rw [Real.sqrt_sq (sub_nonneg.mpr hy)] at h
  unfold R
  linarith

theorem submultiplicative {p q : Q} (hp : Good p) (hq : Good q)
    {t : ℝ} (ht : 0<t) (ht' : t≤1) : R (conv p q) t ≤ R p t * R q t := by
  set X := R p t
  set Y := R q t
  have hx : p.m ≤ X := left_bound hp ht ht'
  have hy : q.m ≤ Y := left_bound hq ht ht'
  have hxy := mul_le_mul hx hy hq.1 (hp.1.trans hx)
  have hsqx : p.b ≤ X^2 := (abs_le.mp hp.2).2.trans (pow_le_pow_left₀ hp.1 hx 2)
  have hsqy : q.b ≤ Y^2 := (abs_le.mp hq.2).2.trans (pow_le_pow_left₀ hq.1 hy 2)
  apply compare
  · change (1+t)*(p.m*q.m) ≤ 2*(X*Y)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') (mul_nonneg hp.1 hq.1)]
  · have ex := root_aux hp ht
    have ey := root_aux hq ht
    change X^2-(1+t)*p.m*X+t*p.b=0 at ex
    change Y^2-(1+t)*q.m*Y+t*q.b=0 at ey
    have id : (1+t)*aux (conv p q) t (X*Y) = t*(X^2-p.b)*(Y^2-q.b) := by
      unfold aux conv
      dsimp
      linear_combination (Y^2+t*q.b)*ex + ((1+t)*p.m*X)*ey
    exact nonneg_of_mul_nonneg_right (id.symm ▸ mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr hsqx)) (sub_nonneg.mpr hsqy)) (by linarith : 0 < 1+t)

/-- Denominator-cleared equation for z p'(z)/(2p(z))−1 = w,
    normalized at x=t z with t=w/(1+w). -/
theorem inverse_equation (p : Q) (t z : ℝ) :
    aux p t (t*z) = t*(t*poly p z-(1-t)*(p.m*z-p.b)) := by unfold aux poly; ring

#print axioms submultiplicative
#print axioms sharp
end SignedQuad
