module

public import Vu.StubbornSincExpansion
public import Vu.StubbornShellBound
public import Vu.StubbornSlackEncoding
public import Mathlib.Data.Nat.Log
@[expose] public section

/-! Finite first-eligible shell selection and maximization. The chosen
shell depends only on the integer grid point. It is valid simultaneously
throughout its rounding cell and for every coefficient interval of
length at least c*N. -/
namespace Vu.StubbornShellSelection

open Finset
open scoped BigOperators
open Vu.StubbornSlackEncoding
open Vu.StubbornSincExpansion
noncomputable section

variable {k : ℕ}

def shellRadius (k j : ℕ) : ℤ := ((k*2^j : ℕ) : ℤ)
def slackBits (k j : ℕ) : ℕ := Nat.clog 2 (k*2^j+1)

theorem shellRadius_lt_slack (k j : ℕ) :
    shellRadius k j < (2:ℤ)^slackBits k j := by
  have h := Nat.le_pow_clog (by decide : 1 < (2:ℕ)) (k*2^j+1)
  unfold shellRadius
  exact_mod_cast (show k*2^j < 2^slackBits k j by exact Nat.lt_of_succ_le h)

theorem slack_length_le (hk : 0 < k) (j : ℕ) :
    slackBits k j + 2 ≤ Nat.clog 2 k + j + 3 := by
  have h₁ : k*2^j+1 ≤ 2*k*2^j := by
    have hpos : 0 < k*2^j := by positivity
    rw [show 2*k*2^j = 2*(k*2^j) by ring]
    omega
  have h₂ : 2*k*2^j ≤ 2*2^(Nat.clog 2 k)*2^j :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) k))
  have h₃ : 2*2^(Nat.clog 2 k)*2^j = 2^(Nat.clog 2 k+j+1) := by
    rw [pow_succ,pow_add]
    ring
  have h := (Nat.clog_le_iff_le_pow (by decide : 1 < (2:ℕ))).mpr
    (h₁.trans (h₂.trans_eq h₃))
  unfold slackBits
  omega

theorem shell_exists (hk : 0 < k) (t : Fin k → ℤ) (b : Fin k → Bool) :
    ∃ j : ℕ, |Vu.StubbornSlackEncoding.residual t b| ≤ shellRadius k j := by
  let A := (Vu.StubbornSlackEncoding.residual t b).natAbs
  let j := Nat.clog 2 A
  refine ⟨j, ?_⟩
  have h : A ≤ 2^j := Nat.le_pow_clog (by decide) A
  have hh : 2^j ≤ k*2^j := Nat.le_mul_of_pos_left _ hk
  have hi : (A:ℤ) ≤ shellRadius k j := by
    unfold shellRadius
    exact_mod_cast h.trans hh
  simpa [A,Int.natCast_natAbs] using hi

def firstShell (hk : 0 < k) (t : Fin k → ℤ) (b : Fin k → Bool) : ℕ :=
  Nat.find (shell_exists hk t b)

theorem firstShell_eligible (hk : 0 < k) (t : Fin k → ℤ) (b : Fin k → Bool) :
    |Vu.StubbornSlackEncoding.residual t b| ≤ shellRadius k (firstShell hk t b) :=
  Nat.find_spec (shell_exists hk t b)

theorem before_firstShell (hk : 0 < k) (t : Fin k → ℤ) (b : Fin k → Bool)
    {j : ℕ} (hj : j < firstShell hk t b) :
    shellRadius k j < |Vu.StubbornSlackEncoding.residual t b| :=
  lt_of_not_ge (Nat.find_min (shell_exists hk t b) hj)

def shellDecay : ℝ := 1/Real.sqrt 2

theorem shellDecay_pos : 0 < shellDecay := by unfold shellDecay; positivity
theorem shellDecay_lt_one : shellDecay < 1 := by
  unfold shellDecay
  have hs : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact (div_lt_one (by positivity)).mpr hs
theorem shellDecay_sq : shellDecay^2 = (1/2:ℝ) := by
  unfold shellDecay
  rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]

theorem shellDecay_pow_sq (j : ℕ) :
    (shellDecay^j)^2 = 1/(2:ℝ)^j := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,shellDecay_sq,one_div_pow]

def shellScore (t : Fin k → ℤ) (j : ℕ) : ℝ :=
  (Fintype.card (relationWords t (shellRadius k j)) : ℝ) * shellDecay^j

def shellLimit (hk : 0 < k) (t : Fin k → ℤ) : ℕ :=
  (Finset.univ : Finset (Fin k → Bool)).sup (firstShell hk t) + 1

theorem firstShell_lt_limit (hk : 0 < k) (t : Fin k → ℤ) (b : Fin k → Bool) :
    firstShell hk t b < shellLimit hk t :=
  Nat.lt_succ_of_le (Finset.le_sup (f := firstShell hk t) (Finset.mem_univ b))

theorem exists_selected_shell (hk : 0 < k) (t : Fin k → ℤ) :
    ∃ j ∈ Finset.range (shellLimit hk t),
      ∀ i ∈ Finset.range (shellLimit hk t), shellScore t i ≤ shellScore t j := by
  classical
  apply Finset.exists_max_image
  exact ⟨0, Finset.mem_range.mpr (by unfold shellLimit; omega)⟩

def selectedShell (hk : 0 < k) (t : Fin k → ℤ) : ℕ :=
  Classical.choose (exists_selected_shell hk t)

theorem selectedShell_mem (hk : 0 < k) (t : Fin k → ℤ) :
    selectedShell hk t ∈ Finset.range (shellLimit hk t) :=
  (Classical.choose_spec (exists_selected_shell hk t)).1

theorem selectedShell_max (hk : 0 < k) (t : Fin k → ℤ) :
    ∀ i ∈ Finset.range (shellLimit hk t),
      shellScore t i ≤ shellScore t (selectedShell hk t) :=
  (Classical.choose_spec (exists_selected_shell hk t)).2

theorem selectedShell_card_pos (hk : 0 < k) (t : Fin k → ℤ) :
    0 < Fintype.card (relationWords t (shellRadius k (selectedShell hk t))) := by
  let b : Fin k → Bool := fun _ => true
  let i := firstShell hk t b
  have hB : Nonempty (relationWords t (shellRadius k i)) :=
    ⟨⟨b, firstShell_eligible hk t b⟩⟩
  have hpos : 0 < shellScore t i := by
    unfold shellScore
    have hc : 0 < (Fintype.card (relationWords t (shellRadius k i)) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr hB
    exact mul_pos hc (pow_pos shellDecay_pos _)
  have hsel := hpos.trans_le (selectedShell_max hk t i
    (Finset.mem_range.mpr (firstShell_lt_limit hk t b)))
  unfold shellScore at hsel
  have hpc := (mul_pos_iff_of_pos_right (pow_pos shellDecay_pos _)).mp hsel
  exact_mod_cast hpc

theorem layer_card_le (hk : 0 < k) (t : Fin k → ℤ) (j : ℕ) :
    ((Finset.univ : Finset (Fin k → Bool)).filter (fun b => firstShell hk t b = j)).card ≤
      Fintype.card (relationWords t (shellRadius k j)) := by
  classical
  let L := (Finset.univ : Finset (Fin k → Bool)).filter (fun b => firstShell hk t b = j)
  let f : L → relationWords t (shellRadius k j) := fun b =>
    ⟨b.val, (Finset.mem_filter.mp b.property).2 ▸ firstShell_eligible hk t b.val⟩
  have hf : Function.Injective f := fun b c h => Subtype.ext (congrArg (fun z : relationWords t (shellRadius k j) => z.val) h)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem relationWords_card_le (t : Fin k → ℤ) (R : ℤ) :
    Fintype.card (relationWords t R) ≤ 2^k := by
  have hf : Function.Injective (fun b : relationWords t R => b.val) := Subtype.coe_injective
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hf

/-- Grid rounding error in every signed dot product. -/
theorem signDot_rounding_error (h : ℝ) (_hh : 0 ≤ h)
    (t : Fin k → ℤ) (theta : Fin k → ℝ) (b : Fin k → Bool)
    (hcell : ∀ i, |theta i-h*(t i:ℝ)| ≤ h/2) :
    |signDot b theta - h*(Vu.StubbornSlackEncoding.residual t b : ℝ)| ≤
      (k:ℝ)*h/2 := by
  unfold signDot Vu.StubbornSlackEncoding.residual
  rw [Int.cast_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |(if b i then theta i else -(theta i)) - h*((t i * signZ (b i):ℤ):ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, h/2 := by
      apply Finset.sum_le_sum
      intro i _
      cases hb : b i
      · simp only [hb, Bool.false_eq_true, if_false,signZ,Int.cast_mul,Int.cast_neg,Int.cast_one]
        rw [show -theta i-h*((t i:ℝ)*(-1)) = -(theta i-h*(t i:ℝ)) by ring,abs_neg]
        exact hcell i
      · simpa [hb,signZ] using hcell i
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem sincCap_nonneg (L v : ℝ) (hL : 0 < L) : 0 ≤ sincCap L v := by
  unfold sincCap
  split_ifs <;> positivity

theorem sincCap_le_one (L v : ℝ) : sincCap L v ≤ 1 := by
  unfold sincCap
  split_ifs
  · rfl
  · exact min_le_left _ _

/-- The exact dyadic cap, uniform throughout a single rounded cell. -/
theorem firstShell_sinc_cap (hk : 0 < k) (N c L : ℝ) (hN : 0 < N) (hc : 0 < c)
    (hL : c*N ≤ L) (t : Fin k → ℤ) (theta : Fin k → ℝ) (b : Fin k → Bool)
    (hcell : ∀ i, |theta i-(1/(N*(k:ℝ)))*(t i:ℝ)| ≤ (1/(N*(k:ℝ)))/2) :
    sincCap L (signDot b theta) ≤ max 1 (8/c) * (shellDecay^(firstShell hk t b))^2 := by
  let j := firstShell hk t b
  let h := 1/(N*(k:ℝ))
  have hh : 0 < h := by dsimp [h]; positivity
  have hLpos : 0 < L := (mul_pos hc hN).trans_le hL
  change sincCap L (signDot b theta) ≤ max 1 (8/c) * (shellDecay^j)^2
  by_cases hj : j = 0
  · rw [hj,pow_zero,one_pow,mul_one]
    exact (sincCap_le_one _ _).trans (le_max_left ..)
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
    have hprev := before_firstShell hk t b (Nat.pred_lt hj)
    have hprevR : (k:ℝ)*(2:ℝ)^j.pred < |(Vu.StubbornSlackEncoding.residual t b:ℝ)| := by
      exact_mod_cast hprev
    have herr := signDot_rounding_error h hh.le t theta b hcell
    have herr' : |signDot b theta-h*(Vu.StubbornSlackEncoding.residual t b:ℝ)| ≤ 1/(2*N) := by
      apply herr.trans_eq
      dsimp [h]
      field_simp
    have htri : h*|(Vu.StubbornSlackEncoding.residual t b:ℝ)| ≤
        |signDot b theta|+1/(2*N) := by
      have he := abs_add_le (signDot b theta) (h*(Vu.StubbornSlackEncoding.residual t b:ℝ)-signDot b theta)
      rw [show signDot b theta+(h*(Vu.StubbornSlackEncoding.residual t b:ℝ)-signDot b theta) =
          h*(Vu.StubbornSlackEncoding.residual t b:ℝ) by ring,abs_mul,abs_of_nonneg hh.le,
        abs_sub_comm] at he
      linarith only [he,herr']
    have hprevH : (2:ℝ)^j.pred/N < h*|(Vu.StubbornSlackEncoding.residual t b:ℝ)| := by
      have he : (2:ℝ)^j.pred/N = h*((k:ℝ)*(2:ℝ)^j.pred) := by
        dsimp [h]
        field_simp
      rw [he]
      exact mul_lt_mul_of_pos_left hprevR hh
    have hpow : 1 ≤ (2:ℝ)^j.pred := one_le_pow₀ (by norm_num)
    have he : j = j.pred+1 := (Nat.succ_pred_eq_of_pos hjpos).symm
    have hrel : (2:ℝ)^j = (2:ℝ)^j.pred*2 := by conv_lhs => rw [he,pow_succ]
    have hdot : (2:ℝ)^j/(4*N) ≤ |signDot b theta| := by
      rw [hrel]
      have hp := (div_lt_iff₀ hN).mp (hprevH.trans_le htri)
      have hh2 : (1/(2*N))*N = 1/2 := by field_simp <;> ring
      rw [add_mul,hh2] at hp
      apply (div_le_iff₀ (by positivity : 0 < 4*N)).mpr
      nlinarith
    have hdotPos : 0 < |signDot b theta| := (by positivity : 0 < (2:ℝ)^j/(4*N)).trans_le hdot
    have hnonzero : signDot b theta ≠ 0 := abs_pos.mp hdotPos
    have hden : c*(2:ℝ)^j/4 ≤ L*|signDot b theta| := by
      calc
        _ = (c*N)*((2:ℝ)^j/(4*N)) := by field_simp <;> ring
        _ ≤ _ := mul_le_mul hL hdot (by positivity) hLpos.le
    rw [sincCap,if_neg hnonzero,shellDecay_pow_sq]
    calc
      min 1 (2/(L*|signDot b theta|)) ≤ 2/(L*|signDot b theta|) := min_le_right _ _
      _ ≤ 2/(c*(2:ℝ)^j/4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      _ = (8/c)*(1/(2:ℝ)^j) := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

def kernelConstant (c : ℝ) : ℝ := max 1 (8/c)/(1-shellDecay)

theorem kernelConstant_nonneg (c : ℝ) (_hc : 0 < c) : 0 ≤ kernelConstant c :=
  div_nonneg ((by norm_num : (0:ℝ)≤1).trans (le_max_left ..)) (sub_pos.mpr shellDecay_lt_one).le

/-- Actual interval-averaged cosine kernel bounded by the maximum
over a finite collection of cumulative dyadic relation counts. -/
theorem selected_shell_kernel_bound (hk : 0 < k) (N c l u : ℝ)
    (hN : 0 < N) (hc : 0 < c) (hL : c*N ≤ u-l)
    (t : Fin k → ℤ) (theta : Fin k → ℝ)
    (hcell : ∀ i, |theta i-(1/(N*(k:ℝ)))*(t i:ℝ)| ≤ (1/(N*(k:ℝ)))/2) :
    ‖uniformInterval l u (fun x => ∏ i, (Real.cos (x*theta i):ℂ))‖ ≤
      kernelConstant c * (1/2:ℝ)^k * shellScore t (selectedShell hk t) := by
  classical
  have hLpos : 0 < u-l := (mul_pos hc hN).trans_le hL
  have hlu : l < u := sub_pos.mp hLpos
  let j := selectedShell hk t
  let M := shellScore t j
  have hM : 0 ≤ M := by
    dsimp [M,shellScore]
    exact mul_nonneg (by positivity) (pow_nonneg shellDecay_pos.le _)
  let f : (Fin k → Bool) → ℂ := fun b => (sincCap (u-l) (signDot b theta):ℂ)
  have hfNonneg (b : Fin k → Bool) : 0 ≤ sincCap (u-l) (signDot b theta) :=
    sincCap_nonneg _ _ hLpos
  have hf : ∀ b ∈ (Finset.univ : Finset (Fin k → Bool)),
      ‖f b‖ ≤ max 1 (8/c)*(shellDecay^(firstShell hk t b))^2 := by
    intro b _
    exact (by simp [f,Complex.norm_real,abs_of_nonneg (hfNonneg b)] : ‖f b‖ =
      sincCap (u-l) (signDot b theta)).trans_le
      (firstShell_sinc_cap hk N c (u-l) hN hc hL t theta b hcell)
  have hcard : ∀ i ∈ Finset.range (shellLimit hk t),
      (((Finset.univ : Finset (Fin k → Bool)).filter (fun b => firstShell hk t b = i)).card : ℝ) *
        shellDecay^i ≤ M := by
    intro i hi
    have h := layer_card_le hk t i
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (pow_nonneg shellDecay_pos.le _)).trans
      (selectedShell_max hk t i hi)
  have hbound := Vu.StubbornShellBound.layer_sum_bound
    (Finset.univ : Finset (Fin k → Bool)) (firstShell hk t) (shellLimit hk t)
    shellDecay (max 1 (8/c)) M shellDecay_pos.le shellDecay_lt_one
    ((by norm_num : (0:ℝ)≤1).trans (le_max_left ..)) hM f
    (fun b _ => firstShell_lt_limit hk t b) hf hcard
  have hreal : ‖∑ b : Fin k → Bool, f b‖ =
      ∑ b : Fin k → Bool, sincCap (u-l) (signDot b theta) := by
    rw [show (∑ b : Fin k → Bool, f b) =
      ((∑ b : Fin k → Bool, sincCap (u-l) (signDot b theta) : ℝ):ℂ) by
      push_cast; rfl]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun b _ => hfNonneg b))]
  rw [hreal] at hbound
  calc
    _ ≤ (1/2:ℝ)^k * ∑ b : Fin k → Bool, sincCap (u-l) (signDot b theta) :=
      interval_cosine_kernel_cap l u hlu theta
    _ ≤ (1/2:ℝ)^k*(max 1 (8/c)*M/(1-shellDecay)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = kernelConstant c * (1/2:ℝ)^k * shellScore t (selectedShell hk t) := by
      dsimp [kernelConstant,M,j]
      ring

/-- Class kernel bound after substituting the dyadic density upper bound. -/
theorem selected_kernel_class_factor (hk : 0 < k) (c : ℝ) (hc : 0 < c)
    (t : Fin k → ℤ) (r u : ℕ) (hru : u ≤ r) (hrk : r ≤ k)
    (hcard : Fintype.card (relationWords t (shellRadius k (selectedShell hk t))) ≤ 2^(r-u)) :
    kernelConstant c * (1/2:ℝ)^k * shellScore t (selectedShell hk t) ≤
      kernelConstant c / ((2:ℝ)^((k-r)+u)*(Real.sqrt 2)^(selectedShell hk t)) := by
  let j := selectedShell hk t
  have hcardR : (Fintype.card (relationWords t (shellRadius k j)):ℝ) ≤ (2:ℝ)^(r-u) := by
    exact_mod_cast hcard
  have hK : 0 ≤ kernelConstant c := kernelConstant_nonneg c hc
  have he : k = (r-u)+((k-r)+u) := by omega
  have hpow : (2:ℝ)^k = (2:ℝ)^(r-u)*(2:ℝ)^((k-r)+u) := by
    conv_lhs => rw [he,pow_add]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  calc
    _ ≤ kernelConstant c * (1/2:ℝ)^k * ((2:ℝ)^(r-u)*shellDecay^j) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardR (pow_nonneg shellDecay_pos.le _))
        (by positivity)
    _ = _ := by
      dsimp only [shellDecay]
      rw [one_div_pow,one_div_pow,hpow]
      field_simp
      dsimp [j]

/-- Extreme selected shell: j≥4k makes the normalized kernel
exponentially smaller than the single-row sign scale. -/
theorem selected_kernel_extreme_factor (hk : 0 < k) (c : ℝ) (hc : 0 < c)
    (t : Fin k → ℤ) (hj : 4*k ≤ selectedShell hk t) :
    kernelConstant c * (1/2:ℝ)^k * shellScore t (selectedShell hk t) ≤
      kernelConstant c / (2:ℝ)^(2*k) := by
  let j := selectedShell hk t
  have hcardR : (Fintype.card (relationWords t (shellRadius k j)):ℝ) ≤ (2:ℝ)^k := by
    exact_mod_cast relationWords_card_le t (shellRadius k j)
  have hdec : shellDecay^j ≤ shellDecay^(4*k) :=
    pow_le_pow_of_le_one shellDecay_pos.le shellDecay_lt_one.le hj
  have hpow : shellDecay^(4*k) = 1/(2:ℝ)^(2*k) := by
    rw [show 4*k = 2*(2*k) by omega,pow_mul,shellDecay_sq,one_div_pow]
  have hK : 0 ≤ kernelConstant c := kernelConstant_nonneg c hc
  calc
    _ ≤ kernelConstant c*(1/2:ℝ)^k*((2:ℝ)^k*shellDecay^j) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardR (pow_nonneg shellDecay_pos.le _))
        (by positivity)
    _ = kernelConstant c*shellDecay^j := by rw [one_div_pow]; field_simp <;> ring
    _ ≤ kernelConstant c*shellDecay^(4*k) := mul_le_mul_of_nonneg_left hdec hK
    _ = _ := by rw [hpow]; ring

/-- Uniform product kernel bound for independent coefficient intervals,
all using the same integer-grid-selected shell. -/
theorem selected_kernel_class_product {n : ℕ} (hk : 0 < k)
    (N c : ℝ) (hN : 0 < N) (hc : 0 < c)
    (l z : Fin n → ℝ) (hL : ∀ i, c*N ≤ z i-l i)
    (t : Fin k → ℤ) (theta : Fin k → ℝ)
    (hcell : ∀ i, |theta i-(1/(N*(k:ℝ)))*(t i:ℝ)| ≤ (1/(N*(k:ℝ)))/2)
    (r u : ℕ) (hru : u ≤ r) (hrk : r ≤ k)
    (hcard : Fintype.card (relationWords t (shellRadius k (selectedShell hk t))) ≤ 2^(r-u)) :
    (∏ i, ‖uniformInterval (l i) (z i)
      (fun x => ∏ j, (Real.cos (x*theta j):ℂ))‖) ≤
      (kernelConstant c / ((2:ℝ)^((k-r)+u)*(Real.sqrt 2)^(selectedShell hk t)))^n := by
  calc
    _ ≤ ∏ _i : Fin n, kernelConstant c /
      ((2:ℝ)^((k-r)+u)*(Real.sqrt 2)^(selectedShell hk t)) :=
      Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ =>
        (selected_shell_kernel_bound hk N c (l i) (z i) hN hc (hL i) t theta hcell).trans
          (selected_kernel_class_factor hk c hc t r u hru hrk hcard))
    _ = _ := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Extreme-shell product bound for all independent coefficient intervals. -/
theorem selected_kernel_extreme_product {n : ℕ} (hk : 0 < k)
    (N c : ℝ) (hN : 0 < N) (hc : 0 < c)
    (l z : Fin n → ℝ) (hL : ∀ i, c*N ≤ z i-l i)
    (t : Fin k → ℤ) (theta : Fin k → ℝ)
    (hcell : ∀ i, |theta i-(1/(N*(k:ℝ)))*(t i:ℝ)| ≤ (1/(N*(k:ℝ)))/2)
    (hj : 4*k ≤ selectedShell hk t) :
    (∏ i, ‖uniformInterval (l i) (z i)
      (fun x => ∏ j, (Real.cos (x*theta j):ℂ))‖) ≤
      (kernelConstant c / (2:ℝ)^(2*k))^n := by
  calc
    _ ≤ ∏ _i : Fin n, kernelConstant c/(2:ℝ)^(2*k) :=
      Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ =>
        (selected_shell_kernel_bound hk N c (l i) (z i) hN hc (hL i) t theta hcell).trans
          (selected_kernel_extreme_factor hk c hc t hj))
    _ = _ := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

#print axioms shellRadius_lt_slack
#print axioms slack_length_le
#print axioms firstShell_eligible
#print axioms selectedShell_card_pos
#print axioms signDot_rounding_error
#print axioms firstShell_sinc_cap
#print axioms selected_shell_kernel_bound
#print axioms selected_kernel_class_factor
#print axioms selected_kernel_extreme_factor
#print axioms selected_kernel_class_product
#print axioms selected_kernel_extreme_product

end
end Vu.StubbornShellSelection
