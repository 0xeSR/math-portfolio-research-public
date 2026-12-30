import SpielmanGSWDirectionGeneral
import SpielmanGSWMaxStep
open Finset Submodule
open scoped InnerProductSpace
namespace SpielmanGSWGeneral
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}

def picked (A : Finset (Fin n)) (h : A.Nonempty) (old : Option (Fin n)) : Fin n :=
  match old with
  | none => A.max' h
  | some p => if p∈A then p else A.max' h

lemma picked_mem (A : Finset (Fin n)) (h : A.Nonempty) (old : Option (Fin n)) :
    picked A h old ∈ A := by
  cases old with
  | none => exact A.max'_mem h
  | some p =>
    change (if p∈A then p else A.max' h) ∈ A
    split
    next hp => exact hp
    next _ => exact A.max'_mem h

/-- The phase-start set is retained if and only if the previous pivot is alive.
Otherwise the new phase starts with the current alive set. -/
def phaseSet (A V : Finset (Fin n)) (old : Option (Fin n)) : Finset (Fin n) :=
  match old with
  | none => A
  | some p => if p∈A then V else A

lemma alive_subset_phase (A V : Finset (Fin n)) (old : Option (Fin n)) (hAV : A⊆V) :
    A⊆phaseSet A V old := by
  cases old with
  | none => exact Finset.Subset.refl _
  | some p =>
    change A⊆(if p∈A then V else A)
    split
    · exact hAV
    · exact Finset.Subset.refl _

def stepDirection (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) :=
  direction b (alive z) p hp

lemma step_pivot (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) :
    stepDirection b z p hp p = 1 := (direction_valid b (alive z) p hp).1

lemma step_support (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) :
    supportAlive z (stepDirection b z p hp) := (direction_valid b (alive z) p hp).2.1

lemma step_movers (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) :
    (movers (stepDirection b z p hp)).Nonempty :=
  ⟨p,mem_movers.mpr (by rw [step_pivot]; norm_num)⟩

def stepPlus (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) : ℝ :=
  plusStep z (stepDirection b z p hp) (step_movers b z p hp)

def stepMinus (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) : ℝ :=
  minusStep z (stepDirection b z p hp) (step_movers b z p hp)

def stepProb (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) : ℝ :=
  probPlus (stepPlus b z p hp) (stepMinus b z p hp)

def childPlus (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) : Vec n :=
  update z (stepDirection b z p hp) (stepPlus b z p hp)

def childMinus (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) : Vec n :=
  update z (stepDirection b z p hp) (-stepMinus b z p hp)

lemma stepPlus_pos (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) :
    0<stepPlus b z p hp := plus_positive _ _ (step_support b z p hp) _

lemma stepMinus_pos (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) :
    0<stepMinus b z p hp := minus_positive _ _ (step_support b z p hp) _

lemma stepProb_bounds (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) :
    0≤stepProb b z p hp ∧ stepProb b z p hp≤1 :=
  probPlus_bounds (stepPlus_pos b z p hp) (stepMinus_pos b z p hp)

lemma step_centered (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) :
    stepProb b z p hp*stepPlus b z p hp + (1-stepProb b z p hp)*(-stepMinus b z p hp)=0 :=
  probPlus_centered (stepPlus_pos b z p hp) (stepMinus_pos b z p hp)

lemma childPlus_bounded (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) (hz : bounded z) :
    bounded (childPlus b z p hp) := plus_valid _ _ hz (step_support b z p hp) _

lemma childMinus_bounded (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) (hz : bounded z) :
    bounded (childMinus b z p hp) := minus_valid _ _ hz (step_support b z p hp) _

lemma childPlus_card_lt (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) :
    (alive (childPlus b z p hp)).card < (alive z).card := plus_alive_card_lt _ _ (step_support b z p hp) _

lemma childMinus_card_lt (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) :
    (alive (childMinus b z p hp)).card < (alive z).card := minus_alive_card_lt _ _ (step_support b z p hp) _

lemma childPlus_subset (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) :
    alive (childPlus b z p hp)⊆alive z := alive_update_subset _ _ (step_support b z p hp) _

lemma childMinus_subset (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) :
    alive (childMinus b z p hp)⊆alive z := alive_update_subset _ _ (step_support b z p hp) _

/-- Actual finite two-endpoint law, keeping the pivot whenever it is alive and
otherwise taking the largest index among remaining alive coordinates.
The fuel is chosen as n, more than enough because each nonterminal move
freezes at least one coordinate. -/
def expect (b : Fin n → E) (f : Vec n → ℝ) : ℕ → Vec n → Option (Fin n) → ℝ
  | 0,z,_ => f z
  | k+1,z,old =>
    if h : (alive z).Nonempty then
      let p := picked (alive z) h old
      let hp := picked_mem (alive z) h old
      stepProb b z p hp * expect b f k (childPlus b z p hp) (some p) +
        (1-stepProb b z p hp) * expect b f k (childMinus b z p hp) (some p)
    else f z

lemma expect_unfold (b : Fin n → E) (f : Vec n → ℝ) (k : ℕ) (z : Vec n) (old : Option (Fin n))
    (h : (alive z).Nonempty) :
    let p := picked (alive z) h old
    let hp := picked_mem (alive z) h old
    expect b f (k+1) z old =
      stepProb b z p hp * expect b f k (childPlus b z p hp) (some p) +
        (1-stepProb b z p hp)*expect b f k (childMinus b z p hp) (some p) := by
  simp [expect,h]

theorem expect_normalized (b : Fin n → E) (k : ℕ) (z : Vec n) (old : Option (Fin n)) :
    expect b (fun _=>1) k z old=1 := by
  induction k generalizing z old with
  | zero => rfl
  | succ k ih =>
    by_cases h : (alive z).Nonempty
    · rw [expect_unfold b _ k z old h]
      rw [ih,ih]
      ring
    · simp [expect,h]

theorem expect_nonneg (b : Fin n → E) (f : Vec n → ℝ) (hf : ∀ z, 0≤f z)
    (k : ℕ) (z : Vec n) (old : Option (Fin n)) :
    0≤expect b f k z old := by
  induction k generalizing z old with
  | zero => exact hf z
  | succ k ih =>
    by_cases h : (alive z).Nonempty
    · rw [expect_unfold b _ k z old h]
      have hp := stepProb_bounds b z (picked (alive z) h old) (picked_mem _ _ _)
      exact add_nonneg (mul_nonneg hp.1 (ih _ _)) (mul_nonneg (sub_nonneg.mpr hp.2) (ih _ _))
    · simpa [expect,h] using hf z

lemma bounded_terminal_of_not_alive {z : Vec n} (hz : bounded z) (hn : ¬ (alive z).Nonempty) :
    ∀ i, |z i|=1 := by
  intro i
  have he : i∉alive z := fun hi => hn ⟨i,hi⟩
  exact le_antisymm (hz i) (not_mem_alive.mp he)

theorem expect_terminal_identity (b : Fin n → E) (f : Vec n → ℝ) (c : ℝ)
    (hf : ∀ z, (∀ i, |z i|=1) → f z=c) (k : ℕ) (z : Vec n) (old : Option (Fin n))
    (hz : bounded z) (hk : (alive z).card≤k) :
    expect b f k z old = c := by
  induction k generalizing z old with
  | zero =>
    have hn : ¬ (alive z).Nonempty := by
      intro h
      have hp := Finset.card_pos.mpr h
      omega
    exact hf z (bounded_terminal_of_not_alive hz hn)
  | succ k ih =>
    by_cases h : (alive z).Nonempty
    · rw [expect_unfold b f k z old h]
      let p := picked (alive z) h old
      let hp := picked_mem (alive z) h old
      have hplus : (alive (childPlus b z p hp)).card≤k := by
        have hlt := childPlus_card_lt b z p hp
        omega
      have hminus : (alive (childMinus b z p hp)).card≤k := by
        have hlt := childMinus_card_lt b z p hp
        omega
      change stepProb b z p hp * expect b f k (childPlus b z p hp) (some p) +
        (1-stepProb b z p hp)*expect b f k (childMinus b z p hp) (some p)=c
      rw [ih _ _ (childPlus_bounded b z p hp hz) hplus,ih _ _ (childMinus_bounded b z p hp hz) hminus]
      ring
    · simpa [expect,h] using hf z (bounded_terminal_of_not_alive hz h)

theorem coordinate_mean (b : Fin n → E) (k : ℕ) (z : Vec n) (old : Option (Fin n)) (i : Fin n) :
    expect b (fun z=>z i) k z old=z i := by
  induction k generalizing z old with
  | zero => rfl
  | succ k ih =>
    by_cases h : (alive z).Nonempty
    · rw [expect_unfold b _ k z old h]
      rw [ih,ih]
      let p := picked (alive z) h old
      let hp := picked_mem (alive z) h old
      change stepProb b z p hp*(z i+stepPlus b z p hp*stepDirection b z p hp i) +
        (1-stepProb b z p hp)*(z i+(-stepMinus b z p hp)*stepDirection b z p hp i)=z i
      linear_combination (stepDirection b z p hp i) * step_centered b z p hp
    · simp [expect,h]

#print axioms expect_normalized
#print axioms expect_terminal_identity
#print axioms coordinate_mean
end
end SpielmanGSWGeneral
