import SpielmanGaussianModel
import Mathlib.Tactic
open MeasureTheory Set Finset SmoothedGaussian
open scoped RealInnerProductSpace
namespace BiconicSmoothed
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (m n : ℕ) := EuclideanSpace ℝ (Fin n×Fin m)
variable {m n : ℕ}

noncomputable def coeff (x : V m) (y : V n) : Mat m n :=
  WithLp.toLp 2 (fun p : Fin n×Fin m=>y p.1*x p.2)
noncomputable def payoff (A : Mat m n) (x : V m) (y : V n) : ℝ := ⟪A, coeff x y⟫

lemma coeff_norm (x : V m) (y : V n) (hx : ‖x‖=1) (hy : ‖y‖=1) : ‖coeff x y‖=1 := by
  have h : ‖coeff x y‖^2=‖x‖^2*‖y‖^2 := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [Fintype.sum_prod_type]
    change (∑ i : Fin n,∑ j : Fin m,(y i*x j)^2)=(∑ j : Fin m,(x j)^2)*(∑ i : Fin n,(y i)^2)
    simp_rw [mul_pow,←Finset.mul_sum]
    rw [←Finset.sum_mul]
    ring
  rw [hx,hy] at h
  nlinarith [norm_nonneg (coeff x y)]

lemma payoff_diff (A B : Mat m n) (x : V m) (y : V n) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    |payoff A x y-payoff B x y|≤‖A-B‖ := by
  unfold payoff
  rw [←inner_sub_left]
  simpa [coeff_norm x y hx hy] using abs_real_inner_le_norm (A-B) (coeff x y)

def sgn (b : Bool) : ℝ := if b then 1 else -1
lemma sgn_sq (b : Bool) : sgn b ^ 2=1 := by cases b <;> norm_num [sgn]
lemma sgn_abs (b : Bool) : |sgn b|=1 := by cases b <;> norm_num [sgn]

noncomputable def threshold (d : ℕ) : ℝ := 1/((d:ℝ)+1)
lemma threshold_pos (d : ℕ) : 0<threshold d := by unfold threshold; positivity
lemma large_signed_coordinate (x : V m) (hx : ‖x‖=1) :
    ∃ i : Fin m, ∃ b : Bool, threshold m≤sgn b*x i := by
  by_contra! h
  have hs (i : Fin m) : |x i|≤threshold m := by
    by_cases hi : 0≤x i
    · rw [abs_of_nonneg hi]; simpa [sgn] using (h i true).le
    · rw [abs_of_neg (lt_of_not_ge hi)]; simpa [sgn] using (h i false).le
  have hh (i : Fin m) : (x i)^2≤(threshold m)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hs i) 2
  have hsum := Finset.sum_le_sum (fun i (_: i∈(univ : Finset (Fin m)))=>hh i)
  rw [←EuclideanSpace.real_norm_sq_eq,hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  unfold threshold at hsum
  have hp : 0<((m:ℝ)+1)^2 := by positivity
  have hh' : (1:ℝ)≤(m:ℝ)/((m:ℝ)+1)^2 := by simpa [div_pow,mul_one_div] using hsum
  have := (le_div_iff₀ hp).mp hh'
  nlinarith

/-- Two opposing homogeneous conic feasibility certificates. -/
def primal (C : Set (V m)) (D : Set (V n)) (A : Mat m n) (x : V m) : Prop :=
  x∈C ∧ ‖x‖=1 ∧ ∀ y∈D,payoff A x y≤0
def dual (C : Set (V m)) (D : Set (V n)) (A : Mat m n) (y : V n) : Prop :=
  y∈D ∧ ‖y‖=1 ∧ ∀ x∈C,0≤payoff A x y

def certBad (C : Set (V m)) (D : Set (V n)) : Set (Mat m n) :=
  {A | (∃ x,primal C D A x) ∧ (∃ y,dual C D A y)}

abbrev Label (m n : ℕ) := (Fin m×Bool)×(Fin n×Bool)
def labelBad (C : Set (V m)) (D : Set (V n)) (k : Label m n) : Set (Mat m n) :=
  {A | (∃ x,primal C D A x ∧ threshold m≤sgn k.1.2*x k.1.1) ∧
      (∃ y,dual C D A y ∧ threshold n≤sgn k.2.2*y k.2.1)}

def near {E : Type*} [MetricSpace E] (T : Set E) (ε : ℝ) : Set E :=
  {A | ∃ B∈T,dist A B<ε}

lemma near_open {E : Type*} [MetricSpace E] (T : Set E) (ε : ℝ) : IsOpen (near T ε) := by
  have he : near T ε=⋃ B∈T,Metric.ball B ε := by ext x; simp [near,Metric.mem_ball]
  rw [he]
  exact isOpen_iUnion fun B=>isOpen_iUnion fun _=>Metric.isOpen_ball

lemma near_cover (C : Set (V m)) (D : Set (V n)) (ε : ℝ) :
    near (certBad C D) ε ⊆ ⋃ k : Label m n,near (labelBad C D k) ε := by
  rintro A ⟨B,⟨⟨x,hx⟩,⟨y,hy⟩⟩,hAB⟩
  obtain ⟨i,b,hi⟩ := large_signed_coordinate x hx.2.1
  obtain ⟨j,c,hj⟩ := large_signed_coordinate y hy.2.1
  exact mem_iUnion.mpr ⟨((i,b),(j,c)),B,⟨⟨x,hx,hi⟩,⟨y,hy,hj⟩⟩,hAB⟩

noncomputable def direction (k : Label m n) : Mat m n :=
  (sgn k.1.2*sgn k.2.2) • EuclideanSpace.single (k.2.1,k.1.1) (1:ℝ)

lemma direction_norm (k : Label m n) : ‖direction k‖=1 := by
  unfold direction
  simp [norm_smul,Real.norm_eq_abs,abs_mul,sgn_abs]

lemma direction_payoff (k : Label m n) (x : V m) (y : V n) :
    payoff (direction k) x y=(sgn k.1.2*x k.1.1)*(sgn k.2.2*y k.2.1) := by
  unfold payoff direction
  rw [real_inner_smul_left,PiLp.inner_apply]
  change (sgn k.1.2*sgn k.2.2)*(∑ p : Fin n×Fin m,coeff x y p * EuclideanSpace.single (k.2.1,k.1.1) (1:ℝ) p)=_
  simp [EuclideanSpace.single_apply,coeff,mul_ite]
  ring

lemma line_payoff_gap (a : Mat m n) (k : Label m n) (s t : ℝ) (x : V m) (y : V n) :
    payoff (a+t • direction k) x y-payoff (a+s • direction k) x y =
      (t-s)*(sgn k.1.2*x k.1.1)*(sgn k.2.2*y k.2.1) := by
  unfold payoff at *
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rw [show ⟪direction k, coeff x y⟫=_ from direction_payoff k x y]
  ring

/-- Every signed coordinate line intersects each labeled ill-posed tube
in a set of diameter bounded independently of the geometry of the cones. -/
theorem slice_diameter (C : Set (V m)) (D : Set (V n)) (k : Label m n)
    (a : Mat m n) (ε : ℝ) (s t : ℝ) (hst : s≤t)
    (hs : a+s • direction k∈near (labelBad C D k) ε)
    (ht : a+t • direction k∈near (labelBad C D k) ε) :
    t-s≤2*ε/(threshold m*threshold n) := by
  obtain ⟨B,⟨_,⟨y,hy,hyJ⟩⟩,hB⟩ := hs
  obtain ⟨F,⟨⟨x,hx,hxI⟩,_⟩,hF⟩ := ht
  have hBy := hy.2.2 x hx.1
  have hFx := hx.2.2 y hy.1
  have hB' := (payoff_diff (a+s • direction k) B x y hx.2.1 hy.2.1).trans_lt (by simpa [dist_eq_norm] using hB)
  have hF' := (payoff_diff (a+t • direction k) F x y hx.2.1 hy.2.1).trans_lt (by simpa [dist_eq_norm] using hF)
  have hBg := (neg_lt_of_abs_lt hB')
  have hFg := (lt_of_abs_lt hF')
  have hgap := line_payoff_gap a k s t x y
  have hprod : threshold m*threshold n≤(sgn k.1.2*x k.1.1)*(sgn k.2.2*y k.2.1) :=
    mul_le_mul hxI hyJ (threshold_pos n).le ((threshold_pos m).le.trans hxI)
  have hmul := mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hst)
  apply (le_div_iff₀ (mul_pos (threshold_pos m) (threshold_pos n))).mpr
  linarith

#print axioms slice_diameter
end BiconicSmoothed
