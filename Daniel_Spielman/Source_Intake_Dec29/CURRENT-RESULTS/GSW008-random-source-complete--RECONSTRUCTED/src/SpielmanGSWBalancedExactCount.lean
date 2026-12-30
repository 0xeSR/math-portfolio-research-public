import SpielmanGSWBalancedFiniteLaw
import Mathlib.Tactic
open Finset
open scoped BigOperators InnerProductSpace
namespace SpielmanGSWBalanced
open SpielmanGSWGeneral
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}

def countReal (z : Vec n) : ℝ := ∑ i, (z i+1)/2

theorem count_update (z u : Vec n) (δ : ℝ) (hu : ∑ i,u i=0) :
    countReal (update z u δ)=countReal z := by
  unfold countReal
  have he : ∀ i, ((update z u δ) i+1)/2=(z i+1)/2+(δ/2)*u i := by
    intro i; unfold update; ring
  simp_rw [he,sum_add_distrib,←mul_sum,hu,mul_zero,add_zero]

theorem count_childPlus (b : Fin n→E) (z : Vec n) (p : Fin n) (hp : p∈alive z)
    (hz : bounded z) (hc : integerCount z) :
    countReal (childPlus b z p hp)=countReal z :=
  count_update z _ _ (step_zeroSum _ _ _ _ (other_alive z hz hc p hp))

theorem count_childMinus (b : Fin n→E) (z : Vec n) (p : Fin n) (hp : p∈alive z)
    (hz : bounded z) (hc : integerCount z) :
    countReal (childMinus b z p hp)=countReal z :=
  count_update z _ _ (step_zeroSum _ _ _ _ (other_alive z hz hc p hp))

theorem expect_count_invariant (b : Fin n→E) (f : Vec n→ℝ) (v : ℝ)
    (fuel : ℕ) (z : Vec n) (old : Option (Fin n)) (hz : bounded z) (hc : integerCount z)
    (h : ∀ w,countReal w=countReal z→f w=v) :
    expect b f fuel z old=v := by
  induction fuel generalizing z old with
  | zero => exact h _ rfl
  | succ k ih =>
    by_cases ha : (alive z).Nonempty
    · rw [expect_unfold b _ k z old ha]
      let p := picked (alive z) ha old
      let hp := picked_mem (alive z) ha old
      let zp := childPlus b z p hp
      let zm := childMinus b z p hp
      have hP : expect b f k zp (some p)=v :=
        ih zp (some p) (childPlus_bounded _ _ _ _ hz) (childPlus_integerCount _ _ _ _ hz hc)
          (fun w hw=>h w (hw.trans (count_childPlus _ _ _ _ hz hc)))
      have hM : expect b f k zm (some p)=v :=
        ih zm (some p) (childMinus_bounded _ _ _ _ hz) (childMinus_integerCount _ _ _ _ hz hc)
          (fun w hw=>h w (hw.trans (count_childMinus _ _ _ _ hz hc)))
      change stepProb b z p hp*expect b f k zp (some p)+(1-stepProb b z p hp)*expect b f k zm (some p)=v
      rw [hP,hM]
      ring
    · simpa [expect,ha] using h z rfl

theorem expect_congr_count (b : Fin n→E) (f g : Vec n→ℝ)
    (fuel : ℕ) (z : Vec n) (old : Option (Fin n)) (hz : bounded z) (hc : integerCount z)
    (h : ∀ w,countReal w=countReal z→f w=g w) :
    expect b f fuel z old=expect b g fuel z old := by
  induction fuel generalizing z old with
  | zero => exact h _ rfl
  | succ k ih =>
    by_cases ha : (alive z).Nonempty
    · rw [expect_unfold b f k z old ha,expect_unfold b g k z old ha]
      let p := picked (alive z) ha old
      let hp := picked_mem (alive z) ha old
      let zp := childPlus b z p hp
      let zm := childMinus b z p hp
      have hP : expect b f k zp (some p)=expect b g k zp (some p) :=
        ih zp (some p) (childPlus_bounded _ _ _ _ hz) (childPlus_integerCount _ _ _ _ hz hc)
          (fun w hw=>h w (hw.trans (count_childPlus _ _ _ _ hz hc)))
      have hM : expect b f k zm (some p)=expect b g k zm (some p) :=
        ih zm (some p) (childMinus_bounded _ _ _ _ hz) (childMinus_integerCount _ _ _ _ hz hc)
          (fun w hw=>h w (hw.trans (count_childMinus _ _ _ _ hz hc)))
      change stepProb b z p hp*expect b f k zp (some p)+(1-stepProb b z p hp)*expect b f k zm (some p)=_
      rw [hP,hM]
    · simpa [expect,ha] using h z rfl

theorem sum_coordinates_eq_of_count (z w : Vec n) (h : countReal w=countReal z) :
    ∑ i,w i=∑ i,z i := by
  unfold countReal at h
  have he (x : Vec n) : (∑ i,(x i+1)/2) = (∑ i,x i)/2+(n:ℝ)/2 := by
    rw [←sum_div,sum_add_distrib]
    simp
    ring
  rw [he w,he z] at h
  linarith

theorem expect_terminal_and_fixed (b : Fin n→E) (f : Vec n→ℝ) (v : ℝ)
    (fuel : ℕ) (z : Vec n) (old : Option (Fin n)) (hz : bounded z) (hc : integerCount z)
    (hf : (alive z).card≤fuel)
    (h : ∀ w,(∀ i,|w i|=1)→countReal w=countReal z→f w=v) :
    expect b f fuel z old=v := by
  induction fuel generalizing z old with
  | zero =>
    apply h z _ rfl
    apply bounded_terminal_of_not_alive hz
    intro hn
    have he := card_pos.mpr hn
    omega
  | succ k ih =>
    by_cases ha : (alive z).Nonempty
    · rw [expect_unfold b _ k z old ha]
      let p := picked (alive z) ha old
      let hp := picked_mem (alive z) ha old
      let zp := childPlus b z p hp
      let zm := childMinus b z p hp
      have hkp : (alive zp).card≤k := by have hlt := childPlus_card_lt b z p hp; dsimp [zp]; omega
      have hkm : (alive zm).card≤k := by have hlt := childMinus_card_lt b z p hp; dsimp [zm]; omega
      have hP : expect b f k zp (some p)=v :=
        ih zp (some p) (childPlus_bounded _ _ _ _ hz) (childPlus_integerCount _ _ _ _ hz hc)
          hkp (fun w ht hw=>h w ht (hw.trans (count_childPlus _ _ _ _ hz hc)))
      have hM : expect b f k zm (some p)=v :=
        ih zm (some p) (childMinus_bounded _ _ _ _ hz) (childMinus_integerCount _ _ _ _ hz hc)
          hkm (fun w ht hw=>h w ht (hw.trans (count_childMinus _ _ _ _ hz hc)))
      change stepProb b z p hp*expect b f k zp (some p)+(1-stepProb b z p hp)*expect b f k zm (some p)=v
      rw [hP,hM]
      ring
    · simpa [expect,ha] using h z (bounded_terminal_of_not_alive hz ha) rfl

def treatedCount (z : Vec n) : ℕ := (univ.filter (fun i=>z i=1)).card

theorem treatedCount_eq_countReal (z : Vec n) (hz : ∀ i,|z i|=1) :
    (treatedCount z:ℝ)=countReal z := by
  unfold treatedCount countReal
  have he (i : Fin n) : (z i+1)/2=(if z i=1 then (1:ℝ) else 0) := by
    by_cases h : 0≤z i
    · have he := hz i
      rw [abs_of_nonneg h] at he
      simp [he]
    · have he := hz i
      rw [abs_of_nonpos (le_of_not_ge h)] at he
      have hneg : z i= -1 := by linarith
      norm_num [hneg]
  simp_rw [he]
  rw [←Finset.sum_filter]
  simp

/-- Exact finite support guarantee: actual distribution is entirely on
    integral assignments with exactly the original expected treated count. -/
theorem actual_fixed_size_probability_one (b : Fin n→E) (z : Vec n) (hz : bounded z)
    (k : ℕ) (hk : countReal z=(k:ℝ)) :
    expect b (fun w=>if (∀ i,|w i|=1) ∧ treatedCount w=k then 1 else 0) n z none=1 := by
  have hc : integerCount z := ⟨(k:ℤ),by simpa [countReal] using hk⟩
  apply expect_terminal_and_fixed _ _ _ _ _ _ hz hc
  · simpa using card_le_univ (alive z)
  · intro w hw hcount
    have h : treatedCount w=k := by
      exact_mod_cast ((treatedCount_eq_countReal w hw).trans (hcount.trans hk))
    simp [hw,h]

end
end SpielmanGSWBalanced
#print axioms SpielmanGSWBalanced.actual_fixed_size_probability_one
