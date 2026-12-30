import Mathlib.Tactic
namespace RankTwo
noncomputable section
abbrev Q := ℝ × ℝ
def C (d : ℝ) := d*(d-1)/2
def cut (d : ℝ) (p : Q) (z : ℝ) := z^2-d*p.1*z+C d*p.2
def poly (k : ℕ) (p : Q) (z : ℝ) := z^k*cut (k+2) p z
def conv (p q : Q) : Q := (p.1*q.1, p.2*q.2)
/-- Normalized signed elementary coefficients, with signs excluded. -/
def coeff (p : Q) : ℕ → ℝ
  | 0 => 1
  | 1 => p.1
  | 2 => p.2
  | _+3 => 0

theorem def14 (p q : Q) (j : ℕ) : coeff (conv p q) j = coeff p j * coeff q j := by
  rcases j with _|(_|(_|j)) <;> simp [coeff,conv]

def Mixed (p : Q) := 0 < p.1 ∧ p.2 < 0 ∧ -(p.1^2)/2 ≤ p.2
def K (d t : ℝ) := 1+(d-1)*t
def L (d t : ℝ) := t*(d-1)*(1+(d-2)*t/2)
def disc (d t : ℝ) (p : Q) := (K d t *p.1)^2 - 4*L d t*p.2
noncomputable def S (d t : ℝ) (p : Q) := (K d t*p.1 + Real.sqrt (disc d t p))/2
/-- Clearing denominators in w=(mz−(d−1)b)/(z²−dmz+C b), and putting t=w/(1+w). -/
theorem inverse_equation (d t z : ℝ) (p : Q) :
    (t*z)^2-K d t*p.1*(t*z)+L d t*p.2 =
      t*(t*cut d p z-(1-t)*(p.1*z-(d-1)*p.2)) := by unfold K L cut C; ring

private theorem coefs {d t : ℝ} (hd : 2≤d) (ht : 0<t) :
    1≤K d t ∧ 0<L d t ∧ L d t < (K d t)^2 := by
  have a : 0<d-1 := by linarith
  have b : 0≤(d-2)*t := mul_nonneg (by linarith) ht.le
  constructor
  · unfold K; nlinarith [mul_pos a ht]
  constructor
  · unfold L; exact mul_pos (mul_pos ht a) (by linarith)
  · unfold K L
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0≤d) a.le) (sq_nonneg t),mul_nonneg a.le ht.le]

theorem right_of {d t : ℝ} {p : Q} (hd : 2≤d) (ht : 0<t) (hp : Mixed p) :
    K d t*p.1 < S d t p := by
  have ⟨hk,hl,_⟩ := coefs hd ht
  have hsq : (K d t*p.1)^2 < disc d t p := by
    unfold disc
    nlinarith [mul_neg_of_pos_of_neg hl hp.2.1]
  have h := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rw [Real.sqrt_sq (mul_nonneg (by linarith) hp.1.le)] at h
  unfold S; linarith

theorem both {d t : ℝ} {p q : Q} (hd : 2≤d) (ht : 0<t) (hp : Mixed p) (hq : Mixed q) :
    0 ≤ disc d t (conv p q) ∧ S d t (conv p q) < S d t p * S d t q := by
  obtain ⟨hk,hl,hlk⟩ := coefs hd ht
  have hm := mul_pos hp.1 hq.1
  have hbb := mul_pos_of_neg_of_neg hp.2.1 hq.2.1
  have b₁ : -p.2 ≤ p.1^2 /2 := by linarith [hp.2.2]
  have b₂ : -q.2 ≤ q.1^2 /2 := by linarith [hq.2.2]
  have bnd := mul_le_mul b₁ b₂ (neg_nonneg.mpr hq.2.1.le) (by positivity)
  have b4 : 4*(p.2*q.2) ≤ (p.1*q.1)^2 := by nlinarith
  have hb := mul_le_mul hlk.le b4 (by positivity : 0≤4*(p.2*q.2)) (sq_nonneg (K d t))
  have dmax : disc d t (conv p q) ≤ (K d t*(p.1*q.1))^2 := by
    unfold disc conv
    dsimp
    nlinarith [mul_pos hl hbb]
  constructor
  · unfold disc conv; dsimp; nlinarith only [hb]
  · have h := Real.sqrt_le_sqrt dmax
    rw [Real.sqrt_sq (mul_nonneg (by linarith) hm.le)] at h
    have hs : S d t (conv p q) ≤ K d t*(p.1*q.1) := by change (K d t*(p.1*q.1) + Real.sqrt (disc d t (conv p q)))/2 ≤ _; linarith
    have kpos : 0 < K d t := by linarith
    have kp := mul_pos kpos hp.1
    have kq := mul_pos kpos hq.1
    have hx := right_of hd ht hp
    have hy := right_of hd ht hq
    have strict := mul_lt_mul_of_pos_left hy (kp.trans hx)
    have weak := mul_le_mul_of_nonneg_right hx.le kq.le
    have gain := mul_nonneg (sub_nonneg.mpr hk) (mul_nonneg kpos.le hm.le)
    calc
      _ ≤ K d t*(p.1*q.1) := hs
      _ ≤ (K d t*p.1)*(K d t*q.1) := by nlinarith only [gain]
      _ ≤ S d t p*(K d t*q.1) := weak
      _ < _ := strict

theorem top_root {d t : ℝ} {p : Q} (h : 0≤disc d t p) :
    (S d t p)^2-K d t*p.1*S d t p+L d t*p.2=0 ∧
    ∀ y:ℝ, y^2-K d t*p.1*y+L d t*p.2=0 → y≤S d t p := by
  have e := Real.sq_sqrt h
  have s := Real.sqrt_nonneg (disc d t p)
  constructor
  · unfold S; unfold disc at e ⊢; linear_combination e/4
  · intro y eq
    by_contra! hlt
    unfold S at hlt
    have pos : 0<2*y-K d t*p.1-Real.sqrt (disc d t p) := by linarith
    have pos' : 0<2*y-K d t*p.1+Real.sqrt (disc d t p) := by linarith
    have bad := mul_pos pos pos'
    unfold disc at e bad
    nlinarith only [e,eq,bad]

/-- Source logarithmic derivative identity at every nonzero z. -/
theorem actual_moment (k : ℕ) (p : Q) {z : ℝ} (hz : z ≠ 0) :
    z*deriv (poly k p) z-(k+2:ℝ)*poly k p z =
      (k+2:ℝ)*z^k*(p.1*z-((k+2:ℝ)-1)*p.2) := by
  let d : ℝ := k+2
  have hc : HasDerivAt (cut d p) (2*z-d*p.1) z := by
    unfold cut
    convert ((((hasDerivAt_pow 2 z).sub ((hasDerivAt_id z).const_mul (d*p.1))).add_const (C d*p.2))) using 1 <;> simp [id_eq]
  have hh := ((hasDerivAt_pow k z).mul hc).deriv
  change z*deriv ((fun x : ℝ => x^k) * cut d p) z - _ = _
  rw [hh]
  unfold poly cut C d
  cases k with
  | zero => simp; ring
  | succ k => simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]; ring

/-- For normalized e₂ of a nonnegative-rooted partner q, 0≤v≤n² by Newton.
The output either has b=0 or again belongs to the adjoined signed class. -/
theorem mixed_closed {p : Q} (hp : Mixed p) {n v : ℝ} (hn : 0<n) (hv : 0<v) (hb : v ≤ n^2) :
    Mixed (conv p (n,v)) := by
  change 0<p.1*n ∧ p.2*v<0 ∧ -(p.1*n)^2 /2 ≤ p.2*v
  refine ⟨mul_pos hp.1 hn, mul_neg_of_neg_of_pos hp.2.1 hv, ?_⟩
  have h := mul_le_mul_of_nonpos_left hb hp.2.1.le
  have j := mul_le_mul_of_nonneg_right hp.2.2 (sq_nonneg n)
  nlinarith only [h,j]

def moment (d : ℝ) (p : Q) (z : ℝ) := (p.1*z-(d-1)*p.2)/(cut d p z)
theorem moment_eq_actual (k : ℕ) (p : Q) {z : ℝ} (hz : z≠0)
    (hcut : cut (k+2) p z ≠ 0) :
    z*deriv (poly k p) z / ((k+2:ℝ)*poly k p z)-1 = moment (k+2) p z := by
  have he := actual_moment k p hz
  unfold moment poly at *
  have hK : (k+2:ℝ) ≠ 0 := by positivity
  field_simp [hK, hcut, pow_ne_zero _ hz]
  linear_combination he

private theorem oneK (d : ℝ) : K d 1 = d := by unfold K; ring
private theorem oneL (d : ℝ) : L d 1 = C d := by unfold L C; ring
private theorem pos_disc {d t : ℝ} {p : Q} (hd : 2≤d) (ht : 0<t)
    (hm : 0<p.1) (hb : 4*p.2 ≤ p.1^2) : 0 < disc d t p := by
  obtain ⟨hk,hl,he⟩ := coefs hd ht
  have h := mul_le_mul_of_nonneg_left hb hl.le
  have j := mul_lt_mul_of_pos_right he (sq_pos_of_pos hm)
  unfold disc; nlinarith only [h,j]

def IsInv (d t : ℝ) (p : Q) (z : ℝ) :=
  S d 1 p < z ∧ moment d p z = t/(1-t) ∧
    ∀ y, S d 1 p < y → moment d p y = t/(1-t) → y ≤ z

theorem actual_inverse {d t : ℝ} {p : Q} (hd : 2≤d) (ht : 0<t) (ht' : t<1)
    (hm : 0<p.1) (hb : 4*p.2 ≤ p.1^2) : IsInv d t p (S d t p/t) := by
  let l := S d 1 p
  have hd0 := pos_disc hd (by norm_num : (0:ℝ)<1) hm hb
  have hdt := pos_disc hd ht hm hb
  have htop := top_root hd0.le
  rw [oneK,oneL] at htop
  have hlroot : cut d p l = 0 := htop.1
  have hsqrt := Real.sqrt_pos.2 hd0
  have hh : d*p.1<2*l := by unfold l S; rw [oneK]; linarith
  have hdp := mul_pos (by linarith : 0<d) hm
  have hl : 0<l := by linarith
  have hder : 0 < p.1*l - (d-1)*p.2 := by
    unfold cut C at hlroot
    by_contra! hz
    have a := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤d) hz
    have b := mul_pos hl (sub_pos.mpr hh)
    nlinarith only [a,b,hlroot]
  have sq := top_root hdt.le
  have ef := inverse_equation d t l p
  rw [hlroot] at ef
  have bad : (t*l)^2-K d t*p.1*(t*l)+L d t*p.2 < 0 := by
    rw [ef]; have hv := mul_pos (sub_pos.mpr ht') hder
    nlinarith only [mul_pos ht hv]
  have sb : K d t*p.1 ≤ 2*S d t p := by unfold S; linarith [Real.sqrt_nonneg (disc d t p)]
  have upper : t*l < S d t p := by
    by_contra! low
    have h₁ : 0≤t*l-S d t p := by linarith
    have h₂ : 0≤t*l+S d t p-K d t*p.1 := by linarith
    nlinarith only [mul_nonneg h₁ h₂,sq.1,bad]
  have hz : l < S d t p/t := (lt_div_iff₀ ht).mpr (by linarith)
  have outward : ∀ y : ℝ, l<y → 0 < cut d p y := by
    intro y hy
    have h₁ : 0<y-l := by linarith
    have h₂ : 0<y+l-d*p.1 := by linarith
    unfold cut at hlroot ⊢
    nlinarith only [mul_pos h₁ h₂,hlroot]
  refine ⟨hz,?_,?_⟩
  · unfold moment
    apply (div_eq_div_iff (outward _ hz).ne' (sub_pos.mpr ht').ne').mpr
    have eq := inverse_equation d t (S d t p/t) p
    have cancel : t*(S d t p/t)=S d t p := by field_simp
    rw [cancel,sq.1] at eq
    have ej := (mul_eq_zero.mp eq.symm).resolve_left ht.ne'
    nlinarith only [ej]
  · intro y hy he
    unfold moment at he
    have he' := (div_eq_div_iff (outward _ hy).ne' (sub_pos.mpr ht').ne').mp he
    have eq : (t*y)^2-K d t*p.1*(t*y)+L d t*p.2 = 0 := by
      rw [inverse_equation]; have : t*cut d p y-(1-t)*(p.1*y-(d-1)*p.2)=0 := by linarith
      rw [this,mul_zero]
    apply (le_div_iff₀ ht).mpr
    linarith only [sq.2 (t*y) eq]

def UpperLevel (d w : ℝ) (p : Q) (z : ℝ) :=
  S d 1 p < z ∧ moment d p z = w ∧
    ∀ y, S d 1 p < y → moment d p y = w → y ≤ z

/-- Actual largest inverse-moment levels for arbitrary signed pairs and every source w>0. -/
theorem source_endpoint {d w : ℝ} {p q : Q} (hd : 2≤d) (hw : 0<w)
    (hp : Mixed p) (hq : Mixed q) :
    ∃ X Y Z : ℝ, UpperLevel d w p X ∧ UpperLevel d w q Y ∧
      UpperLevel d w (conv p q) Z ∧ Z < (w/(1+w))*X*Y := by
  let t := w/(1+w)
  have den : 0<1+w := by linarith
  have ht : 0<t := div_pos hw den
  have hut : t<1 := (div_lt_one den).mpr (by linarith)
  have hwt : t/(1-t)=w := by unfold t; field_simp; ring
  have hp4 : 4*p.2 ≤ p.1^2 := by nlinarith [hp.2.1,sq_nonneg p.1]
  have hq4 : 4*q.2 ≤ q.1^2 := by nlinarith [hq.2.1,sq_nonneg q.1]
  have b₁ : -p.2 ≤ p.1^2 /2 := by linarith [hp.2.2]
  have b₂ : -q.2 ≤ q.1^2 /2 := by linarith [hq.2.2]
  have bnd := mul_le_mul b₁ b₂ (neg_nonneg.mpr hq.2.1.le) (by positivity)
  have b4 : 4*(p.2*q.2) ≤ (p.1*q.1)^2 := by nlinarith
  have convertI : ∀ (r : Q) (z : ℝ), IsInv d t r z → UpperLevel d w r z := by
    intro r z h; simpa only [IsInv,UpperLevel,hwt] using h
  refine ⟨S d t p/t, S d t q/t, S d t (conv p q)/t,
    convertI _ _ (actual_inverse hd ht hut hp.1 hp4),
    convertI _ _ (actual_inverse hd ht hut hq.1 hq4),
    convertI _ _ (actual_inverse hd ht hut (mul_pos hp.1 hq.1) b4), ?_⟩
  change _ < t * _ * _
  have hh := (both hd ht hp hq).2
  have hr : t*(S d t p/t)*(S d t q/t)=(S d t p*S d t q)/t := by field_simp
  rw [hr]
  exact (div_lt_div_iff_of_pos_right ht).mpr hh

#print axioms source_endpoint

#print axioms actual_inverse

#print axioms actual_moment
#print axioms both
#print axioms top_root
end
end RankTwo
