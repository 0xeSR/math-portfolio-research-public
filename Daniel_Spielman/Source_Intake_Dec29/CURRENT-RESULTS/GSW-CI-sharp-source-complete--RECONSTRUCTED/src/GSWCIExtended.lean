import GSWCILower
namespace GSWCI
noncomputable section
open Finset
variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [Fintype Ω]

def centeredRule (center : Ω → Observed ι → ℝ) : IntervalRule ι Ω :=
  fun j y => (center j y-(|center j y|+2*‖y‖),center j y+(|center j y|+2*‖y‖))

theorem centered_guarantee (w : Ω → ℝ) (hw : Law w) (s : Ω → Assignment ι)
    (center : Ω → Observed ι → ℝ) (x : Potential ι) :
    coverage w s maxRule x ≤ coverage w s (centeredRule center) x := by
  apply prob_mono hw
  intro j hj
  have h1 := hj.1
  have h2 := hj.2
  change -2*‖obs (s j) x‖ ≤ ate x at h1
  change ate x ≤ 2*‖obs (s j) x‖ at h2
  constructor
  · change center j (obs (s j) x)-(|center j (obs (s j) x)|+2*‖obs (s j) x‖) ≤ ate x
    linarith [le_abs_self (center j (obs (s j) x))]
  · change ate x ≤ center j (obs (s j) x)+(|center j (obs (s j) x)|+2*‖obs (s j) x‖)
    linarith [neg_le_abs (center j (obs (s j) x))]

abbrev UpperRule (ι Ω : Type*) := Ω → Observed ι → Option ℝ

def upperCovers (U : UpperRule ι Ω) (s : Ω → Assignment ι) (x : Potential ι) (j : Ω) : Prop :=
  match U j (obs (s j) x) with
  | none => True
  | some a => ate x ≤ a

def upperInf (U : UpperRule ι Ω) (s : Ω → Assignment ι) (x : Potential ι) (j : Ω) : Prop :=
  U j (obs (s j) x) = none

theorem ate_add (x y : Potential ι) : ate (x+y) = ate x+ate y := by
  unfold ate
  rw [← add_div,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  ring

theorem obs_add_spike_unseen (s : Ω → Assignment ι) (x : Potential ι) (p : ι × Bool)
    (A : ℝ) (j : Ω) (h : ¬ seen s p j) : obs (s j) (x+spike p A) = obs (s j) x := by
  have hx := unseen_obs_spike s p A j h
  funext i
  have hi := congrFun hx i
  change spike p A (i,s j i) = 0 at hi
  change x (i,s j i) + spike p A (i,s j i) = x (i,s j i)
  rw [hi,add_zero]

theorem upper_cover_event_bound (w : Ω → ℝ) (hw : Law w) (s : Ω → Assignment ι)
    (U : UpperRule ι Ω) (c : ℝ) (valid : ∀ x, c ≤ prob w (upperCovers U s x))
    (x : Potential ι) (p : ι × Bool) :
    c ≤ prob w (fun j => seen s p j ∨ upperInf U s x j) := by
  classical
  let e : Ω → ℝ := fun j => (U j (obs (s j) x)).getD 0
  let M : ℝ := (∑ j, |e j|)+1
  let y := x+spike p (M-ate x)
  have hy : ate y = M := by rw [show y = x+spike p (M-ate x) from rfl,ate_add,ate_spike]; ring
  refine (valid y).trans (prob_mono hw ?_)
  intro j hc
  by_cases hs : seen s p j
  · exact Or.inl hs
  · right
    have ho : obs (s j) y = obs (s j) x := obs_add_spike_unseen s x p _ j hs
    unfold upperCovers at hc
    rw [ho,hy] at hc
    unfold upperInf
    cases hh : U j (obs (s j) x) with
    | none => rfl
    | some a =>
      rw [hh] at hc
      have hm : M ≤ a := hc
      have he : e j = a := by simp [e,hh]
      have hle : |e j| ≤ ∑ k, |e k| :=
        single_le_sum (fun k _ => abs_nonneg (e k)) (mem_univ j)
      have ha := (le_abs_self (e j)).trans hle
      dsimp [M] at hm
      rw [he] at ha
      linarith

theorem split_union_complement (w : Ω → ℝ) (hw : Law w) (p q : Ω → Prop) :
    prob w (fun j => p j ∨ q j) + prob w (fun j => ¬p j ∨ q j) =
    1+prob w q := by
  classical
  unfold prob
  rw [← hw.2,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hp : p j <;> by_cases hq : q j <;> simp [hp,hq]

theorem upper_infinite_forced (w : Ω → ℝ) (hw : Law w) (s : Ω → Assignment ι)
    (U : UpperRule ι Ω) (c : ℝ) (valid : ∀ x, c ≤ prob w (upperCovers U s x))
    (x : Potential ι) :
    2*c-1 ≤ prob w (upperInf U s x) := by
  let i : ι := Classical.arbitrary _
  have h1 := upper_cover_event_bound w hw s U c valid x (i,true)
  have h2 := upper_cover_event_bound w hw s U c valid x (i,false)
  have hp : seen s (i,false) = (fun j => ¬seen s (i,true) j) := by
    funext j
    apply propext
    cases h : s j i <;> simp [seen,h]
  rw [hp] at h2
  have hs := split_union_complement w hw (seen s (i,true)) (upperInf U s x)
  linarith

#print axioms centered_guarantee
#print axioms upper_cover_event_bound
#print axioms upper_infinite_forced
end
end GSWCI
