module

public import Vu.StubbornRounding
public import Vu.PortSupport

@[expose] public section

/-! Finite dyadic-slab loss estimates for randomized rounding. All sign and
rounding expectations are actual finite sums, not abstract probabilities. -/
namespace Vu.StubbornRoundingSlabs

open Finset
open scoped BigOperators
open Classical
open Vu.StubbornRounding
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sgn (b : Bool) : ℝ := if b then 1 else -1

def X (v : ι → ℝ) (b : ι → Bool) : ℝ := ∑ i, sgn (b i) * v i

def Y (v : ι → ℝ) (ω b : ι → Bool) : ℝ := ∑ i, sgn (b i) * (rounded (v i) (ω i) : ℝ)

def cubeAvg (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ b, f b)/(2:ℝ)^(Fintype.card ι)

def cubeMass (P : (ι → Bool) → Prop) : ℝ := cubeAvg (fun b => if P b then 1 else 0)

lemma cubeAvg_nonneg (f : (ι → Bool) → ℝ) (hf : ∀ b, 0 ≤ f b) : 0 ≤ cubeAvg f :=
  div_nonneg (sum_nonneg fun b _ => hf b) (by positivity)

lemma cubeAvg_mono (f g : (ι → Bool) → ℝ) (h : ∀ b, f b ≤ g b) :
    cubeAvg f ≤ cubeAvg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun b _ => h b) (by positivity)

lemma cubeAvg_const (c : ℝ) : cubeAvg (ι := ι) (fun _ => c) = c := by
  unfold cubeAvg
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_bool]
  push_cast
  field_simp

lemma cubeAvg_const_mul (c : ℝ) (f : (ι → Bool) → ℝ) :
    cubeAvg (fun b => c*f b) = c*cubeAvg f := by
  unfold cubeAvg
  rw [← mul_sum, mul_div_assoc]

lemma cubeAvg_finsum {α : Type*} (s : Finset α) (f : α → (ι → Bool) → ℝ) :
    cubeAvg (fun b => ∑ j ∈ s, f j b) = ∑ j ∈ s, cubeAvg (f j) := by
  unfold cubeAvg
  rw [sum_comm, sum_div]

lemma cubeMass_nonneg (P : (ι → Bool) → Prop) : 0 ≤ cubeMass P := by
  apply cubeAvg_nonneg
  intro b
  split <;> norm_num

lemma cubeMass_le_one (P : (ι → Bool) → Prop) : cubeMass P ≤ 1 := by
  rw [← cubeAvg_const (ι := ι) 1]
  apply cubeAvg_mono
  intro b
  split <;> norm_num

lemma cubeMass_mono {P Q : (ι → Bool) → Prop} (h : ∀ b, P b → Q b) :
    cubeMass P ≤ cubeMass Q := by
  apply cubeAvg_mono
  intro b
  by_cases hp : P b
  · simp [hp,h b hp]
  · by_cases hq : Q b <;> simp [hp,hq]

lemma cubeAvg_expect_comm (v : ι → ℝ) (f : (ι → Bool) → (ι → Bool) → ℝ) :
    StubbornRounding.expect v (fun ω => cubeAvg (f ω)) = cubeAvg (fun b => StubbornRounding.expect v (fun ω => f ω b)) := by
  unfold StubbornRounding.expect cubeAvg
  simp_rw [← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm]

lemma eventProb_mono (v : ι → ℝ) {P Q : (ι → Bool) → Prop} (h : ∀ b, P b → Q b) :
    eventProb v P ≤ eventProb v Q := by
  apply expect_mono
  intro b
  by_cases hp : P b
  · simp [hp,h b hp]
  · by_cases hq : Q b <;> simp [hp,hq]

lemma eventProb_eq_zero (v : ι → ℝ) (P : (ι → Bool) → Prop) (h : ∀ b, ¬P b) :
    eventProb v P = 0 := by
  simp [eventProb, StubbornRounding.expect, h]

lemma eventProb_markov (v : ι → ℝ) (f : (ι → Bool) → ℝ) (hf : ∀ b, 0 ≤ f b)
    (a : ℝ) (ha : 0<a) : eventProb v (fun b => a < f b) ≤ StubbornRounding.expect v f /a := by
  apply (le_div_iff₀ ha).2
  unfold eventProb
  rw [mul_comm, ← expect_const_mul]
  apply expect_mono
  intro b
  by_cases h : a < f b
  · simp [h,h.le]
  · simp [h,hf]

lemma X_abs_le (v : ι → ℝ) (b : ι → Bool) : |X v b| ≤ ∑ i, |v i| := by
  unfold X
  calc
    _ ≤ ∑ i, |sgn (b i)*v i| := abs_sum_le_sum_abs _ _
    _ = _ := by
      apply sum_congr rfl
      intro i _
      cases hb : b i <;> simp [sgn,hb]

lemma displacement (v : ι → ℝ) (ω b : ι → Bool) :
    Y v ω b - X v b = ∑ i, sgn (b i) * error (v i) (ω i) := by
  unfold X Y
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold error
  ring

theorem displacement_tail (v : ι → ℝ) (b : ι → Bool) (a : ℝ) (ha : 0<a) :
    eventProb v (fun ω => a < |Y v ω b-X v b|) ≤ (Fintype.card ι : ℝ)/(4*a^2) := by
  simp_rw [displacement]
  have h := rounding_tail v (fun i => sgn (b i)) a ha
  have he : (∑ i : ι, (sgn (b i))^2) = Fintype.card ι := by
    calc
      _ = ∑ _i : ι, (1:ℝ) := by
        apply sum_congr rfl
        intro i _
        cases hb : b i <;> norm_num [sgn,hb]
      _ = _ := by simp
  rw [he] at h
  convert h using 1
  ring

/-- Sign mass falsely moved to |Y|≤a from outside |X|≤2a. -/
def loss (v : ι → ℝ) (a : ℝ) (ω : ι → Bool) : ℝ :=
  cubeMass (fun b => |Y v ω b| ≤ a ∧ 2*a < |X v b|)

lemma dyadic_shell_exists (J : ℕ) (a x : ℝ) (ha : 0<a)
    (hx : 2*a<x) (hmax : x≤(2:ℝ)^(J+1)*a) :
    ∃ j ∈ range J, (2:ℝ)^(j+1)*a < x ∧ x≤(2:ℝ)^(j+2)*a := by
  induction J with
  | zero => norm_num at hmax; linarith
  | succ J ih =>
    by_cases h : x ≤ (2:ℝ)^(J+1)*a
    · obtain ⟨j,hj,hlo,hhi⟩ := ih h
      exact ⟨j,range_mono (Nat.le_succ J) hj,hlo,hhi⟩
    · exact ⟨J,mem_range.mpr (Nat.lt_succ_self J),lt_of_not_ge h,hmax⟩

def major (N a : ℝ) (J : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range J, if x ≤ (2:ℝ)^(j+2)*a then N/((2:ℝ)^(j+1)*a)^2 else 0

lemma major_nonneg (N a : ℝ) (J : ℕ) (x : ℝ) (hN : 0≤N) : 0 ≤ major N a J x := by
  apply sum_nonneg
  intro j _
  split <;> positivity

lemma inverse_sq_le_major (N a x : ℝ) (J : ℕ) (hN : 0≤N) (ha : 0<a)
    (hx : 2*a<x) (hmax : x≤(2:ℝ)^(J+1)*a) : N/x^2 ≤ major N a J x := by
  obtain ⟨j,hj,hlo,hhi⟩ := dyadic_shell_exists J a x ha hx hmax
  calc
    N/x^2 ≤ N/((2:ℝ)^(j+1)*a)^2 := by
      apply div_le_div_of_nonneg_left hN (by positivity)
      apply sq_le_sq' (by linarith [show 0≤(2:ℝ)^(j+1)*a by positivity]) hlo.le
    _ = (if x ≤ (2:ℝ)^(j+2)*a then N/((2:ℝ)^(j+1)*a)^2 else 0) := by simp [hhi]
    _ ≤ major N a J x := by
      apply single_le_sum _ hj
      intro l _
      split <;> positivity

lemma geom_shift_le_one (J : ℕ) : (∑ j ∈ range J, (1/2:ℝ)^(j+1)) ≤ 1 := by
  have h : (∑ j ∈ range J, (1/2:ℝ)^(j+1)) = 1-(1/2:ℝ)^J := by
    induction J with
    | zero => simp
    | succ J ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have hnon : 0 ≤ (1/2:ℝ)^J := by positivity
  linarith

lemma expected_loss_le_major (v : ι → ℝ) (a : ℝ) (ha : 0<a) (J : ℕ)
    (hmax : ∀ b, |X v b|≤(2:ℝ)^(J+1)*a) :
    StubbornRounding.expect v (loss v a) ≤ cubeAvg (fun b => major (Fintype.card ι) a J (|X v b|)) := by
  unfold loss cubeMass
  rw [cubeAvg_expect_comm]
  apply cubeAvg_mono
  intro b
  by_cases hx : 2*a < |X v b|
  · have hpos : 0 < |X v b| := by linarith
    have hsub : ∀ ω : ι → Bool, (|Y v ω b| ≤ a ∧ 2*a< |X v b|) →
        |X v b|/2< |Y v ω b-X v b| := by
      intro ω hω
      have ht := abs_sub_le (X v b) (Y v ω b) 0
      rw [sub_zero,sub_zero,abs_sub_comm (X v b) (Y v ω b)] at ht
      linarith [hω.1]
    calc
      _ = eventProb v (fun ω => |Y v ω b| ≤ a ∧ 2*a < |X v b|) := rfl
      _ ≤ eventProb v (fun ω => |X v b|/2< |Y v ω b-X v b|) := eventProb_mono v hsub
      _ ≤ (Fintype.card ι : ℝ)/(4*(|X v b|/2)^2) := displacement_tail _ _ _ (by positivity)
      _ = (Fintype.card ι : ℝ)/(|X v b|)^2 := by ring
      _ ≤ _ := inverse_sq_le_major _ a _ J (by positivity) ha hx (hmax b)
  · have he : eventProb v (fun ω => |Y v ω b| ≤ a ∧ 2*a < |X v b|) = 0 :=
      eventProb_eq_zero _ _ (fun _ h => hx h.2)
    change eventProb v (fun ω => |Y v ω b| ≤ a ∧ 2*a < |X v b|) ≤ _
    rw [he]
    exact major_nonneg _ _ _ _ (by positivity)

/-- Dyadic shell estimate E loss ≤ 2 κ h/a. It holds for the actual uniform
sign average and actual independent integer rounding. -/
theorem dyadic_expected_loss (v : ι → ℝ) (h a κ : ℝ) (hh : 0<h) (hha : h≤a)
    (hk : 0≤κ) (hn : h^2=(Fintype.card ι : ℝ))
    (hsmall : ∀ s≥h, cubeMass (fun b => |X v b|≤s) ≤ κ*s/h) :
    StubbornRounding.expect v (loss v a) ≤ 2*κ*h/a := by
  have ha := lt_of_lt_of_le hh hha
  let M : ℝ := ∑ i, |v i|
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (M/a) (show (1:ℝ)<2 by norm_num)
  have hmax : ∀ b, |X v b|≤(2:ℝ)^(J+1)*a := by
    intro b
    have hM := (div_lt_iff₀ ha).mp hJ
    have hb := X_abs_le v b
    change |X v b|≤M at hb
    rw [pow_succ]
    nlinarith [show 0≤(2:ℝ)^J*a by positivity]
  calc
    StubbornRounding.expect v (loss v a) ≤ cubeAvg (fun b => major (Fintype.card ι) a J (|X v b|)) :=
      expected_loss_le_major v a ha J hmax
    _ = ∑ j ∈ range J, (Fintype.card ι : ℝ)/((2:ℝ)^(j+1)*a)^2 *
        cubeMass (fun b => |X v b|≤(2:ℝ)^(j+2)*a) := by
      unfold major
      rw [cubeAvg_finsum]
      apply sum_congr rfl
      intro j _
      unfold cubeMass
      rw [← cubeAvg_const_mul]
      apply congrArg cubeAvg
      funext b
      split <;> simp_all
    _ ≤ ∑ j ∈ range J, (Fintype.card ι : ℝ)/((2:ℝ)^(j+1)*a)^2 *
        (κ*((2:ℝ)^(j+2)*a)/h) := by
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply hsmall
      exact hha.trans (le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num)))
    _ = (2*κ*h/a) * ∑ j ∈ range J, (1/2:ℝ)^(j+1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [← hn, show j+2=(j+1)+1 by omega, pow_succ, div_pow, one_pow]
      field_simp [hh.ne',ha.ne',pow_ne_zero _ (by norm_num : (2:ℝ)≠0)]
      ring
    _ ≤ (2*κ*h/a)*1 := mul_le_mul_of_nonneg_left (geom_shift_le_one J) (by positivity)
    _ = _ := mul_one _


lemma expect_finset_sum {α : Type*} (v : ι → ℝ) (S : Finset α)
    (f : α → (ι → Bool) → ℝ) :
    StubbornRounding.expect v (fun ω => ∑ j ∈ S, f j ω) =
      ∑ j ∈ S, StubbornRounding.expect v (f j) := by
  unfold StubbornRounding.expect
  simp_rw [mul_sum]
  exact sum_comm

lemma eventProb_union_finite {α : Type*} (v : ι → ℝ) (S : Finset α)
    (P : α → (ι → Bool) → Prop) :
    eventProb v (fun ω => ∃ j ∈ S, P j ω) ≤ ∑ j ∈ S, eventProb v (P j) := by
  unfold eventProb
  rw [← expect_finset_sum]
  apply expect_mono
  intro ω
  by_cases h : ∃ j ∈ S, P j ω
  · obtain ⟨j,hj,hp⟩ := h
    have hterm : (if P j ω then (1:ℝ) else 0) = 1 := by simp [hp]
    rw [if_pos ⟨j,hj,hp⟩]
    have hle : (if P j ω then (1:ℝ) else 0) ≤ ∑ i ∈ S, (if P i ω then (1:ℝ) else 0) :=
      single_le_sum (f := fun i => if P i ω then (1:ℝ) else 0)
        (fun i _ => by by_cases hi : P i ω <;> norm_num [hi]) hj
    rw [hterm] at hle
    exact hle
  · rw [if_neg h]
    apply sum_nonneg
    intro j _
    split <;> norm_num

lemma eventProb_union (v : ι → ℝ) (P Q : (ι → Bool) → Prop) :
    eventProb v (fun ω => P ω ∨ Q ω) ≤ eventProb v P + eventProb v Q := by
  unfold eventProb StubbornRounding.expect
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (productWeight_nonneg _ _)
  by_cases hp : P b <;> by_cases hq : Q b <;> norm_num [hp,hq]

lemma exists_not_of_eventProb_lt_one (v : ι → ℝ) (P : (ι → Bool) → Prop)
    (h : eventProb v P < 1) : ∃ b, ¬P b := by
  by_contra! hb
  have he : eventProb v P = 1 := by
    unfold eventProb
    simp only [hb, if_true, StubbornRounding.expect_const]
  linarith

lemma cubeMass_le_sum (P Q S : (ι → Bool) → Prop)
    (hf : ∀ b, P b → Q b ∨ S b) : cubeMass P ≤ cubeMass Q + cubeMass S := by
  unfold cubeMass cubeAvg
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro b _
  by_cases hp : P b
  · rcases hf b hp with hq | hs
    · by_cases hs : S b <;> norm_num [hp,hq,hs]
    · by_cases hq : Q b <;> norm_num [hp,hq,hs]
  · by_cases hq : Q b <;> by_cases hs : S b <;> norm_num [hp,hq,hs]

lemma rounded_upper_le (v : ι → ℝ) (ω : ι → Bool) (a : ℝ) :
    cubeMass (fun b => |Y v ω b|≤a) ≤ cubeMass (fun b => |X v b|≤2*a) + loss v a ω := by
  apply cubeMass_le_sum
  intro b hb
  by_cases hx : |X v b|≤2*a
  · exact Or.inl hx
  · exact Or.inr ⟨hb,lt_of_not_ge hx⟩

lemma geom_quarter_le_two (J : ℕ) : (∑ j ∈ range J, (1/4:ℝ)^j) ≤ 2 := by
  have h : (∑ j ∈ range J, (1/2:ℝ)^j) = 2*(1-(1/2:ℝ)^J) := by
    induction J with
    | zero => simp
    | succ J ih => rw [sum_range_succ, ih, pow_succ]; ring
  calc
    _ ≤ ∑ j ∈ range J, (1/2:ℝ)^j := sum_le_sum (fun j _ => pow_le_pow_left₀ (by norm_num) (by norm_num) j)
    _ ≤ 2 := by
      rw [h]
      have hnon : 0≤(1/2:ℝ)^J := by positivity
      linarith

/-- Uniform finite probability bound for failing the dyadic upper-loss test
on any prescribed finite set of consecutive dyadic scales. -/
theorem dyadic_bad_probability (v : ι → ℝ) (h κ : ℝ) (hh : 0<h) (hk : 0<κ)
    (hn : h^2=(Fintype.card ι : ℝ))
    (hsmall : ∀ s≥h, cubeMass (fun b => |X v b|≤s)≤κ*s/h) (J : ℕ) :
    eventProb v (fun ω => ∃ j ∈ range J, 16*κ*(2:ℝ)^j < loss v ((2:ℝ)^j*h) ω) ≤ 1/4 := by
  apply (eventProb_union_finite v (range J) _).trans
  calc
    _ ≤ ∑ j ∈ range J, (1/8:ℝ)*(1/4:ℝ)^j := by
      apply sum_le_sum
      intro j _
      have ha : h ≤ (2:ℝ)^j*h := le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
      have hm := eventProb_markov v (loss v ((2:ℝ)^j*h))
        (fun _ => cubeMass_nonneg _) (16*κ*(2:ℝ)^j) (by positivity)
      apply hm.trans
      have hl := dyadic_expected_loss v h ((2:ℝ)^j*h) κ hh ha hk.le hn hsmall
      calc
        _ ≤ (2*κ*h/((2:ℝ)^j*h))/(16*κ*(2:ℝ)^j) := div_le_div_of_nonneg_right hl (by positivity)
        _ = (1/8:ℝ)*(1/4:ℝ)^j := by
          rw [div_pow, one_pow, show (4:ℝ)^j=((2:ℝ)^j)^2 by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num]
          field_simp [hh.ne',hk.ne',pow_ne_zero _ (by norm_num : (2:ℝ)≠0)]
          ring
    _ = (1/8:ℝ)*∑ j ∈ range J, (1/4:ℝ)^j := by rw [mul_sum]
    _ ≤ (1/8:ℝ)*2 := mul_le_mul_of_nonneg_left (geom_quarter_le_two J) (by norm_num)
    _ = _ := by norm_num

lemma dyadic_width_exists (h a : ℝ) (hh : 0<h) (hha : h≤a) :
    ∃ j : ℕ, a≤(2:ℝ)^j*h ∧ (2:ℝ)^j*h≤2*a := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (a/h) (show (1:ℝ)<2 by norm_num)
  have hmax : a≤(2:ℝ)^J*h := ((div_lt_iff₀ hh).mp hJ).le
  clear hJ
  induction J with
  | zero =>
    refine ⟨0,hmax,?_⟩
    norm_num
    linarith
  | succ J ih =>
    by_cases h : a≤(2:ℝ)^J*h
    · exact ih h
    · refine ⟨J+1,hmax,?_⟩
      rw [pow_succ]
      nlinarith [lt_of_not_ge h]

/-- Mass in the original central interval lost to a displacement of >2h. -/
def lowerLoss (v : ι → ℝ) (h t : ℝ) (ω : ι → Bool) : ℝ :=
  cubeMass (fun b => |X v b-t|≤h ∧ 2*h < |Y v ω b-X v b|)

theorem lower_loss_expect (v : ι → ℝ) (h t : ℝ) (hh : 0<h)
    (hn : h^2=(Fintype.card ι : ℝ)) :
    StubbornRounding.expect v (lowerLoss v h t) ≤
      (1/16)*cubeMass (fun b => |X v b-t|≤h) := by
  unfold lowerLoss cubeMass
  rw [cubeAvg_expect_comm, ← cubeAvg_const_mul]
  apply cubeAvg_mono
  intro b
  by_cases hx : |X v b-t|≤h
  · have htail := displacement_tail v b (2*h) (by positivity)
    rw [← hn] at htail
    have he : h^2/(4*(2*h)^2) = (1/16:ℝ) := by field_simp [hh.ne'] <;> ring
    rw [he] at htail
    simpa [hx,eventProb] using htail
  · simp [hx, StubbornRounding.expect_const]

lemma lower_mass_le (v : ι → ℝ) (h t : ℝ) (ω : ι → Bool) :
    cubeMass (fun b => |X v b-t|≤h) ≤ cubeMass (fun b => |Y v ω b-t|≤3*h) + lowerLoss v h t ω := by
  apply cubeMass_le_sum
  intro b hb
  by_cases hdisp : 2*h < |Y v ω b-X v b|
  · exact Or.inr ⟨hb,hdisp⟩
  · left
    have ht := abs_sub_le (Y v ω b) (X v b) t
    linarith [le_of_not_gt hdisp]

/-- Rounded slab vector exists: uniformly linear central-window bound for all
radii a≥h, retained large interval at 3h, and Euclidean error ≤h. -/
theorem rounded_slab_exists (v : ι → ℝ) (h κ t : ℝ) (hh : 0<h) (hk : 0<κ)
    (hn : h^2=(Fintype.card ι : ℝ))
    (hsmall : ∀ s≥h, cubeMass (fun b => |X v b|≤s)≤κ*s/h)
    (hlarge : κ ≤ cubeMass (fun b => |X v b-t|≤h)) :
    ∃ ω : ι → Bool,
      (∀ a≥h, cubeMass (fun b => |Y v ω b|≤a)≤36*κ*a/h) ∧
      κ/2 ≤ cubeMass (fun b => |Y v ω b-t|≤3*h) ∧
      (∑ i, (error (v i) (ω i))^2) ≤ h^2 := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (1/(16*κ)) (show (1:ℝ)<2 by norm_num)
  let badUpper := fun ω : ι → Bool => ∃ j ∈ range J, 16*κ*(2:ℝ)^j < loss v ((2:ℝ)^j*h) ω
  let p := cubeMass (fun b => |X v b-t|≤h)
  let badLower := fun ω : ι → Bool => p/2 < lowerLoss v h t ω
  have hp : 0<p := lt_of_lt_of_le hk hlarge
  have hupper : eventProb v badUpper ≤ 1/4 := dyadic_bad_probability v h κ hh hk hn hsmall J
  have hlower : eventProb v badLower ≤ 1/8 := by
    have he := eventProb_markov v (lowerLoss v h t) (fun _ => cubeMass_nonneg _) (p/2) (by positivity)
    have hl := lower_loss_expect v h t hh hn
    change StubbornRounding.expect v (lowerLoss v h t) ≤ (1/16)*p at hl
    exact he.trans ((div_le_div_of_nonneg_right hl (by positivity)).trans_eq (by field_simp [hp.ne'] <;> ring))
  have hcombined : eventProb v (fun ω => badUpper ω ∨ badLower ω) < 1 :=
    lt_of_le_of_lt ((eventProb_union v badUpper badLower).trans (add_le_add hupper hlower)) (by norm_num)
  obtain ⟨ω,hω⟩ := exists_not_of_eventProb_lt_one v _ hcombined
  have hnotU : ¬badUpper ω := fun h => hω (Or.inl h)
  have hnotL : ¬badLower ω := fun h => hω (Or.inr h)
  have hdyadic : ∀ j : ℕ, loss v ((2:ℝ)^j*h) ω ≤ 16*κ*(2:ℝ)^j := by
    intro j
    by_cases hj : j<J
    · exact le_of_not_gt (fun h => hnotU ⟨j,mem_range.mpr hj,h⟩)
    · have hpow : (2:ℝ)^J ≤ (2:ℝ)^j := pow_le_pow_right₀ (by norm_num) (le_of_not_gt hj)
      have hbig : 1 ≤ 16*κ*(2:ℝ)^j := by
        have h0 := (div_lt_iff₀ (by positivity : 0<16*κ)).mp hJ
        nlinarith [mul_le_mul_of_nonneg_right hpow (show 0≤16*κ by positivity)]
      exact (cubeMass_le_one _).trans hbig
  refine ⟨ω,?_,?_,?_⟩
  · intro a ha
    obtain ⟨j,hja,hj2a⟩ := dyadic_width_exists h a hh ha
    have hscale : h≤(2:ℝ)^j*h := ha.trans hja
    have hsmall' := hsmall (2*((2:ℝ)^j*h)) (by linarith)
    calc
      cubeMass (fun b => |Y v ω b|≤a) ≤ cubeMass (fun b => |Y v ω b|≤(2:ℝ)^j*h) :=
        cubeMass_mono (fun _ h => h.trans hja)
      _ ≤ cubeMass (fun b => |X v b|≤2*((2:ℝ)^j*h)) + loss v ((2:ℝ)^j*h) ω := rounded_upper_le _ _ _
      _ ≤ κ*(2*((2:ℝ)^j*h))/h + 16*κ*(2:ℝ)^j := add_le_add hsmall' (hdyadic j)
      _ = 18*κ*((2:ℝ)^j*h)/h := by field_simp [hh.ne'] <;> ring
      _ ≤ 36*κ*a/h := by
        have h := mul_le_mul_of_nonneg_left hj2a (show 0≤18*κ by positivity)
        exact (div_le_div_of_nonneg_right h hh.le).trans_eq (by ring)
  · have hl := lower_mass_le v h t ω
    have hnot : lowerLoss v h t ω ≤ p/2 := le_of_not_gt hnotL
    change p ≤ cubeMass (fun b => |Y v ω b-t|≤3*h) + lowerLoss v h t ω at hl
    linarith
  · calc
      (∑ i, (error (v i) (ω i))^2) ≤ ∑ i : ι, (1:ℝ) := by
        apply sum_le_sum
        intro i _
        have he := abs_le.mp (error_abs_le (v i) (ω i))
        exact (sq_le_sq' he.1 he.2).trans_eq (by norm_num)
      _ = h^2 := by simp [hn]

#print axioms dyadic_bad_probability
#print axioms lower_loss_expect
#print axioms rounded_slab_exists
#print axioms displacement_tail
#print axioms dyadic_expected_loss

end
end Vu.StubbornRoundingSlabs
