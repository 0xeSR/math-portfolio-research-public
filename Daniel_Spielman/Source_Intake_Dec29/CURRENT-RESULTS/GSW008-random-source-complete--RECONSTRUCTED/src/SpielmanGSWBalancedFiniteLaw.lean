import SpielmanGSWBalancedDirection
import SpielmanGSWFiniteLaw
import Mathlib.Tactic
open Finset Submodule
open scoped InnerProductSpace BigOperators
namespace SpielmanGSWBalanced
open SpielmanGSWGeneral
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}

def stepDirection (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) : Vec n :=
  if h : ((alive z).erase p).Nonempty then
    direction b (alive z) p hp (((alive z).erase p).max' h) (Finset.max'_mem _ h)
  else SpielmanGSWGeneral.direction b (alive z) p hp

lemma step_pivot (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) :
    stepDirection b z p hp p = 1 := by
  unfold stepDirection
  split
  · exact direction_pivot _ _ _ _ _ _
  · exact (direction_valid _ _ _ _).1

lemma step_support (b : Fin n → E) (z : Vec n) (p : Fin n) (hp : p∈alive z) :
    supportAlive z (stepDirection b z p hp) := by
  unfold stepDirection
  split
  · exact direction_support _ _ _ _ _ _
  · exact (direction_valid _ _ _ _).2.1

lemma step_zeroSum (b : Fin n→E) (z : Vec n) (p : Fin n) (hp : p∈alive z)
    (h : ((alive z).erase p).Nonempty) :
    ∑ i,stepDirection b z p hp i=0 := by
  rw [stepDirection,dif_pos h]
  exact direction_zeroSum _ _ _ _ _ _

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


/-- A fractional assignment lies in a fixed-size treatment slice precisely
    when the initial expected count is an integer. -/
def integerCount (z : Vec n) : Prop := ∃ k : ℤ, ∑ i, (z i+1)/2=(k:ℝ)

/-- For an integer expected treated count, singleton fractional states
    cannot occur. This is true for all nonuniform initial probabilities. -/
theorem other_alive (z : Vec n) (hz : bounded z) (hc : integerCount z)
    (p : Fin n) (hp : p∈alive z) : ((alive z).erase p).Nonempty := by
  classical
  by_contra h
  obtain ⟨k,hk⟩ := hc
  let f : Fin n→ℤ := fun i=>if i=p then 0 else if z i=1 then 1 else 0
  have hfrozen (i : Fin n) (hi : i≠p) : |z i|=1 := by
    have hn : i∉alive z := fun hA=>h ⟨i,mem_erase.mpr ⟨hi,hA⟩⟩
    exact le_antisymm (hz i) (not_mem_alive.mp hn)
  have he : ∀ i, (z i+1)/2 =
      (if i=p then (z p+1)/2 else 0)+(f i:ℝ) := by
    intro i
    by_cases hi : i=p
    · subst i; simp [f]
    · have hf := hfrozen i hi
      by_cases hzi : 0≤z i
      · rw [abs_of_nonneg hzi] at hf
        simp [f,hi,hf]
      · rw [abs_of_nonpos (le_of_not_ge hzi)] at hf
        have heq : z i = -1 := by linarith
        norm_num [f,hi,heq]
  have hsum : (∑ i,(z i+1)/2) = (z p+1)/2+((∑ i,f i:ℤ):ℝ) := by
    calc
      _ = ∑ i,((if i=p then (z p+1)/2 else 0)+(f i:ℝ)) := sum_congr rfl (fun i _=>he i)
      _ = _ := by simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,Int.cast_sum]
  rw [hsum] at hk
  have hval : (z p+1)/2=((k-∑ i,f i:ℤ):ℝ) := by rw [Int.cast_sub]; linarith
  have hp' := abs_lt.mp (mem_alive.mp hp)
  have h0 : (0:ℝ)<((k-∑ i,f i:ℤ):ℝ) := by rw [←hval]; linarith
  have h1 : ((k-∑ i,f i:ℤ):ℝ)<1 := by rw [←hval]; linarith
  have h0i : (0:ℤ)<k-∑ i,f i := by exact_mod_cast h0
  have h1i : k-∑ i,f i<(1:ℤ) := by exact_mod_cast h1
  omega

theorem update_integerCount (z u : Vec n) (hc : integerCount z)
    (hu : ∑ i,u i=0) (δ : ℝ) : integerCount (update z u δ) := by
  obtain ⟨k,hk⟩ := hc
  refine ⟨k,?_⟩
  have he : ∀ i, ((update z u δ) i+1)/2=(z i+1)/2+(δ/2)*u i := by
    intro i
    unfold update
    ring
  simp_rw [he,sum_add_distrib,←mul_sum,hu,mul_zero,add_zero]
  exact hk

theorem childPlus_integerCount (b : Fin n→E) (z : Vec n) (p : Fin n)
    (hp : p∈alive z) (hz : bounded z) (hc : integerCount z) :
    integerCount (childPlus b z p hp) :=
  update_integerCount z _ hc (step_zeroSum _ _ _ _ (other_alive z hz hc p hp)) _

theorem childMinus_integerCount (b : Fin n→E) (z : Vec n) (p : Fin n)
    (hp : p∈alive z) (hz : bounded z) (hc : integerCount z) :
    integerCount (childMinus b z p hp) :=
  update_integerCount z _ hc (step_zeroSum _ _ _ _ (other_alive z hz hc p hp)) _

theorem step_direction_energy (b : Fin n→E) (z : Vec n) (hz : bounded z)
    (hc : integerCount z) (p : Fin n) (hp : p∈alive z)
    (C : Finset (Fin n)) (hC : alive z⊆C) (v : E) (K : ℝ)
    (hb : ∀ i j, i≠j→‖b i-b j‖^2≤K) :
    ⟪disc b (stepDirection b z p hp),v⟫_ℝ^2≤
      K*(energy (diffSpan b C) v-energy (diffSpan b ((alive z).erase p)) v) := by
  let h := other_alive z hz hc p hp
  rw [stepDirection,dif_pos h]
  exact direction_energy b _ _ hC p hp _ (Finset.max'_mem _ h) v K
    (hb p _ (mem_erase.mp (Finset.max'_mem _ h)).1.symm)

end
end SpielmanGSWBalanced
#print axioms SpielmanGSWBalanced.other_alive
#print axioms SpielmanGSWBalanced.childPlus_integerCount
#print axioms SpielmanGSWBalanced.expect_terminal_identity
#print axioms SpielmanGSWBalanced.coordinate_mean
#print axioms SpielmanGSWBalanced.step_direction_energy
