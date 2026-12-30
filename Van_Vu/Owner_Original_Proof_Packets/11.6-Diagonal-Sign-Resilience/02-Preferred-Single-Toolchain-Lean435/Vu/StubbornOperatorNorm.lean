module

public import Vu.StubbornPrefixNet
public import Vu.StubbornBoxes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
@[expose] public section

/-! Elementary finite signed-matrix operator-norm estimate, using a
rounded integer Euclidean grid rather than an unformalized volumetric
net theorem. -/
namespace Vu.StubbornOperatorNorm
open scoped BigOperators
open Finset Classical
open Vu.StubbornRoundingSlabs Vu.StubbornPrefixNet
noncomputable section

def sqNorm {n : ℕ} (x : Fin n→ℝ) : ℝ := ∑ i, (x i)^2

theorem sqNorm_nonneg {n : ℕ} (x : Fin n→ℝ) : 0≤sqNorm x :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem sqNorm_scale {n : ℕ} (x : Fin n→ℝ) (c : ℝ) :
    sqNorm (fun i=>c*x i)=c^2*sqNorm x := by
  unfold sqNorm
  simp_rw [mul_pow]
  rw [← mul_sum]

theorem coordinate_sq_le {n : ℕ} (x : Fin n→ℝ) (i : Fin n) :
    x i^2≤sqNorm x := by
  unfold sqNorm
  exact single_le_sum (fun j _=>sq_nonneg (x j)) (mem_univ i)

theorem sqNorm_zero {n : ℕ} (x : Fin n→ℝ) (hx : sqNorm x=0) : x=0 := by
  funext i
  have h := coordinate_sq_le x i
  rw [hx] at h
  change x i=0
  nlinarith [sq_nonneg (x i)]

theorem unit_coord {n : ℕ} (x : Fin n→ℝ) (hx : sqNorm x≤1) (i : Fin n) :
    |x i|≤1 := by
  by_contra! h
  have hsq := (coordinate_sq_le x i).trans hx
  nlinarith [sq_abs (x i),abs_nonneg (x i)]

def bilinear {k n : ℕ} (A : SignRows k n) (x : Fin n→ℝ) (y : Fin k→ℝ) : ℝ :=
  ∑ i, y i * X x (A i)

theorem cube_mgf {n : ℕ} (v : Fin n→ℝ) (t : ℝ) :
    cubeAvg (fun b => Real.exp (t*X v b)) ≤ Real.exp (t^2*sqNorm v/2) := by
  have he : (∑ b : Fin n→Bool, Real.exp (t*X v b)) =
      ∏ i, ∑ z : Bool, Real.exp (t*sgn z*v i) := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro b _
    rw [← Real.exp_sum]
    congr 1
    unfold X
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  unfold cubeAvg
  rw [he,Fintype.card_fin]
  have hden : (2:ℝ)^n = ∏ _ : Fin n, (2:ℝ) := by simp
  rw [hden,← prod_div_distrib]
  have havg : ∀ i : Fin n,
      (∑ z : Bool, Real.exp (t*sgn z*v i))/2 = Real.cosh (t*v i) := by
    intro i
    rw [Fintype.sum_bool,Real.cosh_eq]
    simp [sgn,add_comm]
  simp_rw [havg]
  calc
    _ ≤ ∏ i, Real.exp ((t*v i)^2/2) := by
      apply prod_le_prod₀
      · intro i _
        exact (Real.cosh_pos _).le
      · intro i _
        exact Real.cosh_le_exp_half_sq _
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      unfold sqNorm
      rw [← sum_div,mul_sum]
      apply congrArg (fun z : ℝ => z/2)
      apply sum_congr rfl
      intro i _
      ring

theorem bilinear_mgf {k n : ℕ} (x : Fin n→ℝ) (y : Fin k→ℝ) (t : ℝ) :
    rowAvg (fun A : SignRows k n => Real.exp (t*bilinear A x y)) ≤
      Real.exp (t^2*sqNorm x*sqNorm y/2) := by
  have he : ∀ A : SignRows k n, Real.exp (t*bilinear A x y)=
      ∏ i, Real.exp ((t*y i)*X x (A i)) := by
    intro A
    rw [← Real.exp_sum]
    congr 1
    unfold bilinear
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [he]
  rw [rowAvg_prod (fun i b => Real.exp ((t*y i)*X x b))]
  calc
    _ ≤ ∏ i, Real.exp ((t*y i)^2*sqNorm x/2) := by
      apply prod_le_prod₀
      · intro i _
        apply cubeAvg_nonneg
        intro b
        positivity
      · intro i _
        exact cube_mgf x (t*y i)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      unfold sqNorm
      rw [← sum_div,mul_sum]
      apply congrArg (fun z : ℝ => z/2)
      apply sum_congr rfl
      intro i _
      ring

theorem bilinear_upper_tail {k n : ℕ} (x : Fin n→ℝ) (y : Fin k→ℝ)
    (a t : ℝ) (ht : 0≤t) :
    rowMass (fun A : SignRows k n => a≤bilinear A x y) ≤
      Real.exp (-t*a+t^2*sqNorm x*sqNorm y/2) := by
  have hm : rowMass (fun A : SignRows k n => a≤bilinear A x y) ≤
      rowAvg (fun A : SignRows k n => Real.exp (-t*a)*Real.exp (t*bilinear A x y)) := by
    apply rowAvg_mono
    intro A
    by_cases ha : a≤bilinear A x y
    · rw [if_pos ha,← Real.exp_add,← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left ha ht]
    · simp only [if_neg ha]
      positivity
  refine hm.trans ?_
  rw [rowAvg_const_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (bilinear_mgf x y t) (Real.exp_nonneg _)

theorem bilinear_neg_left {k n : ℕ} (A : SignRows k n) (x : Fin n→ℝ) (y : Fin k→ℝ) :
    bilinear A (fun i=>-x i) y = -bilinear A x y := by
  unfold bilinear X
  simp

theorem sqNorm_neg {n : ℕ} (x : Fin n→ℝ) : sqNorm (fun i=>-x i)=sqNorm x := by
  simp [sqNorm]

/-- Grid vectors of squared norm at most four have bilinear tail
2 exp(−a²/32), adequate for the fixed exponential norm estimate. -/
theorem bilinear_abs_tail {k n : ℕ} (x : Fin n→ℝ) (y : Fin k→ℝ)
    (hx : sqNorm x≤4) (hy : sqNorm y≤4) (a : ℝ) (ha : 0≤a) :
    rowMass (fun A : SignRows k n => a≤|bilinear A x y|) ≤
      2*Real.exp (-a^2/32) := by
  let t := a/16
  have ht : 0≤t := by positivity
  have hN : sqNorm x*sqNorm y≤16 := by
    nlinarith [mul_le_mul hx hy (sqNorm_nonneg y) (by norm_num : (0:ℝ)≤4)]
  have h1 := bilinear_upper_tail x y a t ht
  have h2 := bilinear_upper_tail (fun i=>-x i) y a t ht
  simp_rw [bilinear_neg_left,sqNorm_neg] at h2
  have he : -t*a+t^2*sqNorm x*sqNorm y/2≤ -a^2/32 := by
    have hh := mul_le_mul_of_nonneg_left hN (sq_nonneg t)
    dsimp [t] at *
    nlinarith
  have hcover : ∀ A : SignRows k n, a≤|bilinear A x y| →
      a≤bilinear A x y ∨ a≤-bilinear A x y := by
    intro A hh
    by_cases hb : 0≤bilinear A x y
    · exact Or.inl (by simpa [abs_of_nonneg hb] using hh)
    · exact Or.inr (by simpa [abs_of_neg (lt_of_not_ge hb)] using hh)
  refine (rowMass_mono hcover).trans ((rowMass_or _ _).trans ?_)
  linarith [h1,h2,Real.exp_le_exp.mpr he]

/-- A finite lattice ball at scale 8 sqrt(n), with ample slack
in the coordinate interval. -/
def integerGrid (n : ℕ) : Finset (Fin n→ℤ) :=
  (Fintype.piFinset (fun _ => Finset.Icc (-(16*(n:ℤ))) (16*(n:ℤ)))).filter
    (fun q => sqNorm (fun i => (q i:ℝ))≤130*n)

def gridScale (n : ℕ) : ℝ := 8*Real.sqrt n

def realGrid (n : ℕ) (q : Fin n→ℤ) : Fin n→ℝ :=
  fun i => (q i:ℝ)/gridScale n

theorem realGrid_norm (n : ℕ) (hn : 0<n) (q : Fin n→ℤ) (hq : q∈integerGrid n) :
    sqNorm (realGrid n q)≤4 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hs : gridScale n>0 := by unfold gridScale; positivity
  have hs2 : gridScale n^2=64*n := by
    unfold gridScale
    rw [mul_pow,Real.sq_sqrt hnR.le]
    norm_num
  have hnq := (mem_filter.mp hq).2
  unfold sqNorm realGrid
  simp_rw [div_pow]
  rw [← sum_div,hs2]
  apply (div_le_iff₀ (by positivity)).2
  change sqNorm (fun i => (q i:ℝ)) ≤ 4*(64*n)
  linarith

theorem integerGrid_count (n : ℕ) : ((integerGrid n).card:ℝ)≤(8*Real.exp 130)^n :=
  Vu.StubbornBoxes.count_bounded_indices (integerGrid n) 130 (by norm_num)
    (fun q hq => (mem_filter.mp hq).2)

/-- Every unit squared-norm vector is approximated by flooring at
scale 8 sqrt(n); squared approximation error is at most 1/64. -/
theorem grid_approx (n : ℕ) (hn : 0<n) (x : Fin n→ℝ) (hx : sqNorm x≤1) :
    ∃ q∈integerGrid n, sqNorm (x-realGrid n q)≤1/64 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hs : 0<gridScale n := by unfold gridScale; positivity
  have hs2 : gridScale n^2=64*n := by
    unfold gridScale
    rw [mul_pow,Real.sq_sqrt hnR.le]
    norm_num
  let q : Fin n→ℤ := fun i => ⌊gridScale n*x i⌋
  have herr : ∀ i, |(q i:ℝ)-gridScale n*x i|≤1 := by
    intro i
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (gridScale n*x i)],
      by linarith [Int.floor_le (gridScale n*x i)]⟩
  refine ⟨q,mem_filter.mpr ⟨?_,?_⟩,?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro i
    have hsqrt : Real.sqrt n≤n := by
      nlinarith [Real.sq_sqrt hnR.le,Real.sqrt_nonneg (n:ℝ)]
    have hqabs : |(q i:ℝ)|≤16*n := by
      have ha := abs_sub_le (q i:ℝ) (gridScale n*x i) 0
      rw [sub_zero,sub_zero,abs_mul,abs_of_pos hs] at ha
      have hb := mul_le_mul_of_nonneg_left (unit_coord x hx i) hs.le
      unfold gridScale at *
      nlinarith [herr i]
    exact mem_Icc.mpr ⟨by exact_mod_cast (abs_le.mp hqabs).1,
      by exact_mod_cast (abs_le.mp hqabs).2⟩
  · change sqNorm (fun i => (q i:ℝ))≤130*n
    have hsum : sqNorm (fun i => (q i:ℝ))≤2*gridScale n^2*sqNorm x+2*n := by
      unfold sqNorm
      rw [mul_sum,show (2:ℝ)*n=∑ _ : Fin n, (2:ℝ) by simp; ring,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have he := (sq_le_sq' (abs_le.mp (herr i)).1 (abs_le.mp (herr i)).2)
      nlinarith [sq_nonneg ((q i:ℝ)-2*gridScale n*x i)]
    rw [hs2] at hsum
    nlinarith
  · unfold sqNorm realGrid
    calc
      _ ≤ ∑ _ : Fin n, 1/gridScale n^2 := by
        apply sum_le_sum
        intro i _
        change (x i-(q i:ℝ)/gridScale n)^2≤1/gridScale n^2
        have he : ((q i:ℝ)-gridScale n*x i)^2≤1 := by
          have := (sq_le_sq' (abs_le.mp (herr i)).1 (abs_le.mp (herr i)).2)
          linarith
        apply (le_div_iff₀ (sq_pos_of_pos hs)).2
        have heq : (x i-(q i:ℝ)/gridScale n)^2*gridScale n^2 =
            ((q i:ℝ)-gridScale n*x i)^2 := by field_simp [hs.ne'] <;> ring
        rw [heq]
        exact he
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,hs2]
        field_simp [hnR.ne'] <;> ring


/-- Bilinear form algebra. -/
theorem X_scale {n : ℕ} (x : Fin n→ℝ) (c : ℝ) (b : Fin n→Bool) :
    X (fun i=>c*x i) b=c*X x b := by
  unfold X
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem X_sub {n : ℕ} (x y : Fin n→ℝ) (b : Fin n→Bool) :
    X (x-y) b=X x b-X y b := by
  unfold X
  simp_rw [Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem bilinear_scale {k n : ℕ} (A : SignRows k n)
    (x : Fin n→ℝ) (y : Fin k→ℝ) (a b : ℝ) :
    bilinear A (fun i=>a*x i) (fun i=>b*y i)=a*b*bilinear A x y := by
  unfold bilinear
  simp_rw [X_scale]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem bilinear_sub_left {k n : ℕ} (A : SignRows k n)
    (x y : Fin n→ℝ) (z : Fin k→ℝ) :
    bilinear A (x-y) z=bilinear A x z-bilinear A y z := by
  unfold bilinear
  simp_rw [X_sub,mul_sub,sum_sub_distrib]

theorem bilinear_sub_right {k n : ℕ} (A : SignRows k n)
    (x : Fin n→ℝ) (y z : Fin k→ℝ) :
    bilinear A x (y-z)=bilinear A x y-bilinear A x z := by
  unfold bilinear
  simp_rw [Pi.sub_apply,sub_mul,sum_sub_distrib]

def bilinearValues {k n : ℕ} (A : SignRows k n) : Set ℝ :=
  {a | ∃ x : Fin n→ℝ, ∃ y : Fin k→ℝ,
    sqNorm x≤1 ∧ sqNorm y≤1 ∧ a=|bilinear A x y|}

def bilinearSize {k n : ℕ} (A : SignRows k n) : ℝ := sSup (bilinearValues A)

theorem bilinearValues_nonempty {k n : ℕ} (A : SignRows k n) :
    (bilinearValues A).Nonempty := by
  refine ⟨0,0,0,?_⟩
  simp [sqNorm,bilinear,X]

theorem bilinearValues_bdd {k n : ℕ} (A : SignRows k n) :
    BddAbove (bilinearValues A) := by
  refine ⟨(k:ℝ)*n,?_⟩
  rintro a ⟨x,y,hx,hy,rfl⟩
  unfold bilinear
  calc
    _ ≤ ∑ i, |y i*X x (A i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin k, (n:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      have hsum : (∑ j, |x j|)≤n := by
        calc
          _ ≤ ∑ _ : Fin n, (1:ℝ) := sum_le_sum (fun j _ => unit_coord x hx j)
          _ = _ := by simp
      have hX := (X_abs_le x (A i)).trans hsum
      simpa using mul_le_mul (unit_coord y hy i) hX
        (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    _ = _ := by simp

theorem unit_bilinear_le {k n : ℕ} (A : SignRows k n)
    (x : Fin n→ℝ) (y : Fin k→ℝ) (hx : sqNorm x≤1) (hy : sqNorm y≤1) :
    |bilinear A x y|≤bilinearSize A :=
  le_csSup (bilinearValues_bdd A) ⟨x,y,hx,hy,rfl⟩

theorem bilinearSize_nonneg {k n : ℕ} (A : SignRows k n) : 0≤bilinearSize A := by
  exact (abs_nonneg (bilinear A 0 0)).trans (unit_bilinear_le A 0 0 (by simp [sqNorm]) (by simp [sqNorm]))

/-- Homogeneous bound by the supremum of the bilinear form on
the two unit balls. -/
theorem scaled_bilinear_le {k n : ℕ} (A : SignRows k n)
    (x : Fin n→ℝ) (y : Fin k→ℝ) :
    |bilinear A x y|≤bilinearSize A*Real.sqrt (sqNorm x)*Real.sqrt (sqNorm y) := by
  by_cases hx : sqNorm x=0
  · rw [sqNorm_zero x hx]
    simp [bilinear,X,sqNorm]
  by_cases hy : sqNorm y=0
  · rw [sqNorm_zero y hy]
    simp [bilinear,sqNorm]
  let a := Real.sqrt (sqNorm x)
  let b := Real.sqrt (sqNorm y)
  have ha : 0<a := Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg x) (Ne.symm hx))
  have hb : 0<b := Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg y) (Ne.symm hy))
  have ha2 : a^2=sqNorm x := Real.sq_sqrt (sqNorm_nonneg x)
  have hb2 : b^2=sqNorm y := Real.sq_sqrt (sqNorm_nonneg y)
  let u := fun i => (1/a)*x i
  let v := fun i => (1/b)*y i
  have hu : sqNorm u≤1 := by
    change sqNorm (fun i=>(1/a)*x i)≤1
    rw [sqNorm_scale,← ha2]
    field_simp [ha.ne'] <;> norm_num
  have hv : sqNorm v≤1 := by
    change sqNorm (fun i=>(1/b)*y i)≤1
    rw [sqNorm_scale,← hb2]
    field_simp [hb.ne'] <;> norm_num
  have hx' : (fun i=>a*u i)=x := by funext i; dsimp [u]; field_simp [ha.ne']
  have hy' : (fun i=>b*v i)=y := by funext i; dsimp [v]; field_simp [hb.ne']
  calc
    _ = |bilinear A (fun i=>a*u i) (fun i=>b*v i)| := by rw [hx',hy']
    _ = a*b*|bilinear A u v| := by
      rw [bilinear_scale,abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb]
    _ ≤ a*b*bilinearSize A := mul_le_mul_of_nonneg_left
      (unit_bilinear_le A u v hu hv) (mul_nonneg ha.le hb.le)
    _ = _ := by ring

/-- The 1/8-approximation grid controls the operator norm via
the bilinear supremum. -/
theorem normGood_of_grid {k n : ℕ} (hk : 0<k) (hn : 0<n) (K : ℝ)
    (hK : 0≤K) (A : SignRows k n)
    (hgrid : ∀ q∈integerGrid n, ∀ r∈integerGrid k,
      |bilinear A (realGrid n q) (realGrid k r)|≤K*Real.sqrt n/2) :
    normGood K A := by
  let M := bilinearSize A
  have hM0 : 0≤M := bilinearSize_nonneg A
  have haux : ∀ a∈bilinearValues A, a≤K*Real.sqrt n/2+3*M/8 := by
    rintro a ⟨x,y,hx,hy,rfl⟩
    obtain ⟨q,hq,hqx⟩ := grid_approx n hn x hx
    obtain ⟨r,hr,hry⟩ := grid_approx k hk y hy
    let u := realGrid n q
    let v := realGrid k r
    have hu := realGrid_norm n hn q hq
    have hsmallx : Real.sqrt (sqNorm (x-u))≤1/8 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num; exact hqx)
    have hsmally : Real.sqrt (sqNorm (y-v))≤1/8 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num; exact hry)
    have hys : Real.sqrt (sqNorm y)≤1 := (Real.sqrt_le_left (by norm_num)).mpr (by simpa using hy)
    have hus : Real.sqrt (sqNorm u)≤2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num; exact hu)
    have h1 : |bilinear A (x-u) y|≤M/8 := by
      have hh := scaled_bilinear_le A (x-u) y
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul hsmallx hys (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤1/8)) hM0
      change |bilinear A (x-u) y|≤M/8
      exact hh.trans (by linarith [show bilinearSize A=M from rfl])
    have h2 : |bilinear A u (y-v)|≤M/4 := by
      have hh := scaled_bilinear_le A u (y-v)
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul hus hsmally (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤2)) hM0
      change |bilinear A u (y-v)|≤M/4
      exact hh.trans (by linarith [show bilinearSize A=M from rfl])
    have he : bilinear A x y = bilinear A u v + bilinear A (x-u) y + bilinear A u (y-v) := by
      rw [bilinear_sub_left,bilinear_sub_right]
      ring
    calc
      _ ≤ |bilinear A u v| + |bilinear A (x-u) y| + |bilinear A u (y-v)| := by
        rw [he]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ K*Real.sqrt n/2+M/8+M/4 :=
        add_le_add (add_le_add (hgrid q hq r hr) h1) h2
      _ = _ := by ring
  have hM : M≤K*Real.sqrt n := by
    have hh : M≤K*Real.sqrt n/2+3*M/8 := csSup_le (bilinearValues_nonempty A) haux
    have hn' : 0≤K*Real.sqrt n := by positivity
    linarith
  intro x
  let y : Fin k→ℝ := fun i => X x (A i)
  change sqNorm y≤K^2*(n:ℝ)*sqNorm x
  by_cases hy : sqNorm y=0
  · rw [hy]
    exact mul_nonneg (by positivity) (sqNorm_nonneg x)
  have he : bilinear A x y=sqNorm y := by
    unfold bilinear sqNorm
    simp [y,pow_two]
  have hb := scaled_bilinear_le A x y
  rw [he,abs_of_nonneg (sqNorm_nonneg y)] at hb
  have hsy : 0<Real.sqrt (sqNorm y) := Real.sqrt_pos.mpr
    (lt_of_le_of_ne (sqNorm_nonneg y) (Ne.symm hy))
  have hle : Real.sqrt (sqNorm y)≤M*Real.sqrt (sqNorm x) := by
    apply le_of_mul_le_mul_right _ hsy
    rw [← pow_two,Real.sq_sqrt (sqNorm_nonneg y)]
    exact hb
  have hle' := hle.trans (mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle' 2
  rw [Real.sq_sqrt (sqNorm_nonneg y),mul_pow,mul_pow,
    Real.sq_sqrt (by positivity : (0:ℝ)≤n),Real.sq_sqrt (sqNorm_nonneg x)] at hsq
  exact hsq

/-- Operator norm of the (n−1)×n independent sign prefix with
the deliberately generous fixed constant 512. -/
theorem prefix_norm_exception (n : ℕ) (hn : 2≤n) :
    rowMass (fun A : SignRows (n-1) n => ¬normGood 512 A) ≤
      (1/2:ℝ)*(1/4:ℝ)^n := by
  have hn0 : 0<n := by omega
  have hk : 0<n-1 := by omega
  let a := 512*Real.sqrt n/2
  have ha : 0≤a := by dsimp [a]; positivity
  have hcov : ∀ A : SignRows (n-1) n, ¬normGood 512 A →
      ∃ q∈integerGrid n, ∃ r∈integerGrid (n-1),
        a < |bilinear A (realGrid n q) (realGrid (n-1) r)| := by
    intro A hA
    by_contra! h
    exact hA (normGood_of_grid hk hn0 512 (by norm_num) A h)
  refine (rowMass_mono hcov).trans ((rowMass_union (integerGrid n) _).trans ?_)
  have hsingle : ∀ q∈integerGrid n, ∀ r∈integerGrid (n-1),
      rowMass (fun A : SignRows (n-1) n =>
        a < |bilinear A (realGrid n q) (realGrid (n-1) r)|) ≤ 2*Real.exp (-2048*n) := by
    intro q hq r hr
    refine (rowMass_mono (fun _ h => h.le)).trans ?_
    have hh := bilinear_abs_tail (realGrid n q) (realGrid (n-1) r)
      (realGrid_norm n hn0 q hq) (realGrid_norm (n-1) hk r hr) a ha
    have he : -a^2/32= -2048*n := by
      dsimp [a]
      rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
      ring
    simpa only [he] using hh
  have hcount : (8:ℝ)*Real.exp 130 ≤ Real.exp 133 := by
    have h2 : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 3
    rw [← Real.exp_nat_mul] at he
    norm_num at he
    have hh := mul_le_mul_of_nonneg_right he (Real.exp_nonneg 130)
    rw [← Real.exp_add] at hh
    norm_num at hh
    exact hh
  have hgrid (d : ℕ) : ((integerGrid d).card:ℝ)≤Real.exp (133*d) := by
    refine (integerGrid_count d).trans ?_
    rw [mul_comm 133 (d:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hcount d
  calc
    _ ≤ ∑ q ∈ integerGrid n, ∑ r ∈ integerGrid (n-1), 2*Real.exp (-2048*n) := by
      apply sum_le_sum
      intro q hq
      apply (rowMass_union (integerGrid (n-1)) _).trans
      exact sum_le_sum (hsingle q hq)
    _ = ((integerGrid n).card:ℝ)*((integerGrid (n-1)).card:ℝ)*(2*Real.exp (-2048*n)) := by simp [mul_assoc]
    _ ≤ Real.exp (133*n)*Real.exp (133*((n-1:ℕ):ℝ))*(2*Real.exp (-2048*n)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (hgrid n) (hgrid (n-1)) (by positivity) (by positivity)
    _ = 2*(Real.exp (133*n)*Real.exp (133*((n-1:ℕ):ℝ))*Real.exp (-2048*n)) := by ring
    _ = 2*Real.exp (133*n+133*((n-1:ℕ):ℝ)-2048*n) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 2
      ring
    _ ≤ 2*Real.exp (-4*n) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hle : ((n-1:ℕ):ℝ)≤n := by exact_mod_cast Nat.sub_le n 1
      linarith
    _ ≤ 2*(1/2:ℝ)^(4*n) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa using exp_neg_nat_le_half (4*n)
    _ ≤ 2*(1/2:ℝ)^(2*n+2) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
    _ = _ := by rw [pow_add,pow_mul]; norm_num; ring

#print axioms cube_mgf
#print axioms bilinear_abs_tail
#print axioms grid_approx
#print axioms normGood_of_grid
#print axioms prefix_norm_exception

end
end Vu.StubbornOperatorNorm
