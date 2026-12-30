import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Finset
namespace Rerand
noncomputable section
variable {Ω : Type*} [Fintype Ω]

def avg (f : Ω → ℝ) : ℝ := (∑ j, f j) / Fintype.card Ω

def acceptMass (A : Ω → Prop) : ℝ := by
  classical
  exact avg (fun j => if A j then 1 else 0)

def accepted (A : Ω → Prop) (f : Ω → ℝ) : ℝ := by
  classical
  exact avg (fun j => if A j then f j else 0) / acceptMass A

theorem avg_mono (f g : Ω → ℝ) (h : ∀ j, f j ≤ g j) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum fun j _=>h j) (by positivity)

theorem avg_add (f g : Ω → ℝ) : avg (fun j=>f j+g j)=avg f+avg g := by
  unfold avg
  rw [sum_add_distrib,add_div]

theorem avg_scale (f : Ω → ℝ) (c : ℝ) : avg (fun j=>c*f j)=c*avg f := by
  unfold avg
  rw [← mul_sum,mul_div_assoc]

theorem accept_nonneg (A : Ω → Prop) : 0 ≤ acceptMass A := by
  classical
  unfold acceptMass avg
  positivity

theorem accept_le_one [Nonempty Ω] (A : Ω → Prop) : acceptMass A ≤ 1 := by
  classical
  refine (avg_mono _ (fun _ => 1) (fun j => by split_ifs <;> norm_num)).trans ?_
  unfold avg
  have hn : (Fintype.card Ω:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [hn]

theorem accepted_mono (A : Ω → Prop) (f g : Ω → ℝ) (h : ∀ j, f j ≤ g j) :
    accepted A f ≤ accepted A g := by
  classical
  unfold accepted
  apply div_le_div_of_nonneg_right _ (accept_nonneg A)
  apply avg_mono
  intro j
  by_cases hj : A j <;> simp [hj,h j]

theorem accepted_unconditional (A : Ω → Prop) (f : Ω → ℝ) (hf : ∀ j, 0 ≤ f j) :
    accepted A f ≤ avg f / acceptMass A := by
  classical
  unfold accepted
  apply div_le_div_of_nonneg_right _ (accept_nonneg A)
  apply avg_mono
  intro j
  by_cases hj : A j <;> simp [hj,hf j]

theorem accepted_add (A : Ω → Prop) (f g : Ω → ℝ) :
    accepted A (fun j => f j+g j) = accepted A f+accepted A g := by
  classical
  unfold accepted
  rw [← add_div, ← avg_add]
  congr 1
  apply congrArg avg
  funext j
  by_cases h : A j <;> simp [h]

theorem accepted_scale (A : Ω → Prop) (f : Ω → ℝ) (c : ℝ) :
    accepted A (fun j=>c*f j)=c*accepted A f := by
  classical
  unfold accepted
  rw [← mul_div_assoc,← avg_scale]
  congr 1
  apply congrArg avg
  funext j
  by_cases h : A j <;> simp [h]

theorem accepted_const (A : Ω → Prop) (hp : 0 < acceptMass A) (c : ℝ) :
    accepted A (fun _=>c)=c := by
  classical
  unfold accepted
  have he : (fun j : Ω => if A j then c else 0) = (fun j => c*(if A j then 1 else 0)) := by
    funext j
    by_cases h : A j <;> simp [h]
  rw [he,avg_scale]
  change c*acceptMass A / acceptMass A = c
  field_simp

theorem exp_abs_le (t x : ℝ) : Real.exp (t*|x|) ≤ Real.exp (t*x)+Real.exp (-t*x) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_neg (lt_of_not_ge hx),mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

theorem point_square (x L : ℝ) (hL : 1 ≤ L) :
    x^2 ≤ 8*L + 8/L * Real.exp (Real.sqrt L*|x|-2*L) := by
  let t := Real.sqrt L
  have ht : 0 < t := Real.sqrt_pos.2 (by linarith)
  have ht2 : t^2=L := Real.sq_sqrt (by linarith)
  have he : 0 ≤ 8/L*Real.exp (t*|x|-2*L) := by positivity
  by_cases h : |x| ≤ 2*t
  · have hx := abs_nonneg x
    have habs : |x|^2 = x^2 := sq_abs x
    change x^2 ≤ 8*L+8/L*Real.exp (t*|x|-2*L)
    nlinarith
  · have hd : 0 ≤ t*(|x|-2*t) := mul_nonneg ht.le (sub_nonneg.mpr (le_of_not_ge h))
    have hb : t*(|x|-2*t)/2 ≤ Real.exp (t*(|x|-2*t)/2) :=
      by linarith [Real.add_one_le_exp (t*(|x|-2*t)/2)]
    have hs : (t*(|x|-2*t)/2)^2 ≤ (Real.exp (t*(|x|-2*t)/2))^2 := by
      have : 0 ≤ t*(|x|-2*t)/2 := by positivity
      nlinarith [Real.exp_pos (t*(|x|-2*t)/2)]
    rw [← Real.exp_nat_mul] at hs
    norm_num at hs
    have hre : (2:ℝ)*(t*(|x|-2*t)/2)=t*(|x|-2*t) := by ring
    rw [hre] at hs
    have hsq : (t*(|x|-2*t))^2 ≤ 4*Real.exp (t*(|x|-2*t)) := by nlinarith
    have hscaled : (|x|-2*t)^2 ≤ (4*Real.exp (t*(|x|-2*t)))/L := by
      apply (le_div_iff₀ (show 0<L by linarith)).mpr
      rw [mul_pow,ht2] at hsq
      nlinarith
    have hrewrite : t*(|x|-2*t)=t*|x|-2*L := by nlinarith
    rw [hrewrite] at hscaled
    have hsum : |x|^2 ≤ 8*t^2+2*(|x|-2*t)^2 := by nlinarith [sq_nonneg (|x|-4*t)]
    rw [sq_abs,ht2] at hsum
    change x^2 ≤ 8*L+8/L*Real.exp (t*|x|-2*L)
    have heq : 8/L*Real.exp (t*|x|-2*L) = 2*(4*Real.exp (t*|x|-2*L)/L) := by ring
    rw [heq]
    linarith

theorem conditional_log_square [Nonempty Ω] (A : Ω → Prop) (hp : 0 < acceptMass A)
    (X : Ω → ℝ) (hmgf : ∀ t : ℝ, avg (fun j => Real.exp (t*X j)) ≤ Real.exp (t^2)) :
    accepted A (fun j => (X j)^2) ≤ 16*(1+Real.log (2/acceptMass A)) := by
  let p := acceptMass A
  let L := 1+Real.log (2/p)
  let t := Real.sqrt L
  have hpl : p ≤ 1 := accept_le_one A
  have hL : 1 ≤ L := by
    have h1 : 1 ≤ 2/p := (le_div_iff₀ hp).mpr (by linarith)
    dsimp [L]
    linarith [Real.log_nonneg h1]
  have ht2 : t^2=L := Real.sq_sqrt (by linarith)
  have hExp : accepted A (fun j=>Real.exp (t*|X j|-2*L)) ≤ 1 := by
    have h1 := accepted_unconditional A (fun j=>Real.exp (t*|X j|-2*L)) (fun j=>Real.exp_nonneg _)
    refine h1.trans ?_
    have he : avg (fun j=>Real.exp (t*|X j|-2*L)) ≤ Real.exp (-2*L)*(2*Real.exp L) := by
      have hrew : (fun j=>Real.exp (t*|X j|-2*L)) = (fun j=>Real.exp (-2*L)*Real.exp (t*|X j|)) := by
        funext j
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hrew,avg_scale]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      refine (avg_mono _ _ (fun j => exp_abs_le t (X j))).trans ?_
      rw [avg_add]
      have h1:=hmgf t
      have h2:=hmgf (-t)
      rw [ht2] at h1
      rw [neg_sq,ht2] at h2
      have heq : (fun j=>Real.exp (-t*X j)) = (fun j=>Real.exp ((-t)*X j)) := rfl
      rw [heq]
      linarith
    refine (div_le_div_of_nonneg_right he hp.le).trans ?_
    apply (div_le_iff₀ hp).mpr
    have heL : Real.exp L = Real.exp 1*(2/p) := by
      dsimp [L]
      rw [Real.exp_add,Real.exp_log (by positivity)]
    have he2 : Real.exp (-2*L)*(2*Real.exp L) = 2/Real.exp L := by
      rw [show -2*L=(-L)+(-L) by ring,Real.exp_add,Real.exp_neg]
      field_simp
    rw [he2,heL]
    have hp0 : p≠0 := ne_of_gt hp
    have hpos : 0 < Real.exp 1 := Real.exp_pos _
    apply (div_le_iff₀ (mul_pos hpos (div_pos (by norm_num) hp))).mpr
    field_simp [hp0]
    nlinarith [Real.add_one_le_exp 1]
  calc
    _ ≤ accepted A (fun j => 8*L+8/L*Real.exp (t*|X j|-2*L)) :=
      accepted_mono A _ _ (fun j=>point_square (X j) L hL)
    _ = 8*L + (8/L)*accepted A (fun j=>Real.exp (t*|X j|-2*L)) := by
      rw [accepted_add,accepted_const A hp (8*L),accepted_scale]
    _ ≤ 8*L+(8/L)*1 := by gcongr
    _ ≤ 16*L := by
      have hdiv : 8/L ≤ 8 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith

#print axioms conditional_log_square
end
end Rerand
