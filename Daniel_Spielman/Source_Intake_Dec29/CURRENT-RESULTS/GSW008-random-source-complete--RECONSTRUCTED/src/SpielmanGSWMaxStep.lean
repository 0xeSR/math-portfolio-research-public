import Mathlib.Tactic
open Finset
namespace SpielmanGSWGeneral
noncomputable section
variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ

def alive (z : Vec n) : Finset (Fin n) := univ.filter fun i => |z i|<1

lemma mem_alive {z : Vec n} {i : Fin n} : i∈alive z ↔ |z i|<1 := by simp [alive]
lemma not_mem_alive {z : Vec n} {i : Fin n} : i∉alive z ↔ 1≤|z i| := by
  rw [mem_alive,not_lt]

def bounded (z : Vec n) : Prop := ∀ i, |z i|≤1

def movers (u : Vec n) : Finset (Fin n) := univ.filter fun i => u i≠0

lemma mem_movers {u : Vec n} {i : Fin n} : i∈movers u ↔ u i≠0 := by simp [movers]

def supportAlive (z u : Vec n) : Prop := ∀ i, i∉alive z → u i=0

lemma mover_alive {z u : Vec n} (h : supportAlive z u) {i : Fin n} (hi : i∈movers u) :
    i∈alive z := by
  by_contra hh
  exact (mem_movers.mp hi) (h i hh)

def limitPlus (z u : Vec n) (i : Fin n) : ℝ :=
  if 0<u i then (1-z i)/u i else (-1-z i)/u i

def plusStep (z u : Vec n) (h : (movers u).Nonempty) : ℝ :=
  (movers u).inf' h (limitPlus z u)

def update (z u : Vec n) (δ : ℝ) : Vec n := fun i => z i+δ*u i

lemma limit_positive (z u : Vec n) (h : supportAlive z u) {i : Fin n} (hi : i∈movers u) :
    0<limitPlus z u i := by
  have hz := abs_lt.mp (mem_alive.mp (mover_alive h hi))
  by_cases hp : 0<u i
  · rw [limitPlus,if_pos hp]
    exact div_pos (by linarith [hz.2]) hp
  · rw [limitPlus,if_neg hp]
    have hn : u i<0 := lt_of_le_of_ne (not_lt.mp hp) (mem_movers.mp hi)
    exact div_pos_of_neg_of_neg (by linarith [hz.1]) hn

lemma plus_positive (z u : Vec n) (h : supportAlive z u) (hn : (movers u).Nonempty) :
    0<plusStep z u hn := by
  unfold plusStep
  rw [Finset.lt_inf'_iff]
  intro i hi
  exact limit_positive z u h hi

lemma plus_le_limit (z u : Vec n) (hn : (movers u).Nonempty) {i : Fin n} (hi : i∈movers u) :
    plusStep z u hn ≤ limitPlus z u i := by
  unfold plusStep
  exact Finset.inf'_le _ hi

lemma plus_attained (z u : Vec n) (hn : (movers u).Nonempty) :
    ∃ i∈movers u, plusStep z u hn=limitPlus z u i :=
  Finset.exists_mem_eq_inf' hn (limitPlus z u)

lemma plus_valid (z u : Vec n) (hz : bounded z) (h : supportAlive z u)
    (hn : (movers u).Nonempty) :
    bounded (update z u (plusStep z u hn)) := by
  intro i
  rw [abs_le]
  have hb := abs_le.mp (hz i)
  have hδ := (plus_positive z u h hn).le
  change -1 ≤ z i + plusStep z u hn*u i ∧ z i + plusStep z u hn*u i ≤ 1
  by_cases hu : u i=0
  · simpa [hu] using hb
  have hl := plus_le_limit z u hn (mem_movers.mpr hu)
  by_cases hp : 0<u i
  · rw [limitPlus,if_pos hp] at hl
    have hupp := (le_div_iff₀ hp).mp hl
    constructor <;> linarith [mul_nonneg hδ hp.le,hb.1]
  · have hneg : u i<0 := lt_of_le_of_ne (not_lt.mp hp) hu
    rw [limitPlus,if_neg hp] at hl
    have hlow := (le_div_iff_of_neg hneg).mp hl
    constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos hδ hneg.le,hb.2]

theorem plus_maximal (z u : Vec n) (hz : bounded z) (h : supportAlive z u)
    (hn : (movers u).Nonempty) (δ : ℝ) (hv : bounded (update z u δ)) :
    δ≤plusStep z u hn := by
  obtain ⟨i,hi,he⟩ := plus_attained z u hn
  rw [he]
  have hh := abs_le.mp (hv i)
  change -1≤z i+δ*u i ∧ z i+δ*u i≤1 at hh
  by_cases hp : 0<u i
  · rw [limitPlus,if_pos hp,le_div_iff₀ hp]
    linarith [hh.2]
  · have hneg : u i<0 := lt_of_le_of_ne (not_lt.mp hp) (mem_movers.mp hi)
    rw [limitPlus,if_neg hp,le_div_iff_of_neg hneg]
    linarith [hh.1]

lemma plus_freezes (z u : Vec n) (h : supportAlive z u) (hn : (movers u).Nonempty) :
    ∃ i∈alive z, |update z u (plusStep z u hn) i|=1 := by
  obtain ⟨i,hi,he⟩ := plus_attained z u hn
  refine ⟨i,mover_alive h hi,?_⟩
  unfold update
  rw [he]
  by_cases hp : 0<u i
  · rw [limitPlus,if_pos hp,div_mul_cancel₀ _ hp.ne']
    ring_nf
    norm_num
  · rw [limitPlus,if_neg hp,div_mul_cancel₀ _ (mem_movers.mp hi)]
    ring_nf
    norm_num

lemma alive_update_subset (z u : Vec n) (h : supportAlive z u) (δ : ℝ) :
    alive (update z u δ)⊆alive z := by
  intro i hi
  by_contra hh
  have hu := h i hh
  exact hh (by simpa [mem_alive,update,hu] using hi)

lemma plus_alive_card_lt (z u : Vec n) (h : supportAlive z u) (hn : (movers u).Nonempty) :
    (alive (update z u (plusStep z u hn))).card < (alive z).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨alive_update_subset z u h _,?_⟩
  obtain ⟨i,hi,hf⟩ := plus_freezes z u h hn
  intro he
  have hnew : i∈alive (update z u (plusStep z u hn)) := he ▸ hi
  rw [mem_alive,hf] at hnew
  exact lt_irrefl _ hnew

lemma movers_neg (u : Vec n) : movers (fun i => -u i)=movers u := by ext i; simp [movers]

lemma support_neg {z u : Vec n} (h : supportAlive z u) :
    supportAlive z (fun i => -u i) := by
  intro i hi
  simp [h i hi]

def minusStep (z u : Vec n) (hn : (movers u).Nonempty) : ℝ :=
  plusStep z (fun i => -u i) (by simpa [movers_neg] using hn)

lemma minus_positive (z u : Vec n) (h : supportAlive z u) (hn : (movers u).Nonempty) :
    0<minusStep z u hn := plus_positive _ _ (support_neg h) _

lemma update_neg (z u : Vec n) (δ : ℝ) :
    update z u (-δ) = update z (fun i => -u i) δ := by
  funext i
  unfold update
  ring

lemma minus_valid (z u : Vec n) (hz : bounded z) (h : supportAlive z u)
    (hn : (movers u).Nonempty) :
    bounded (update z u (-minusStep z u hn)) := by
  rw [update_neg]
  exact plus_valid _ _ hz (support_neg h) _

theorem minus_maximal (z u : Vec n) (hz : bounded z) (h : supportAlive z u)
    (hn : (movers u).Nonempty) (δ : ℝ) (hv : bounded (update z u δ)) :
    -minusStep z u hn ≤ δ := by
  have hv' : bounded (update z (fun i => -u i) (-δ)) := by
    rw [← update_neg,neg_neg]
    exact hv
  have hh := plus_maximal z (fun i=> -u i) hz (support_neg h)
    (by simpa [movers_neg] using hn) (-δ) hv'
  change -δ ≤ minusStep z u hn at hh
  linarith

lemma minus_alive_card_lt (z u : Vec n) (h : supportAlive z u) (hn : (movers u).Nonempty) :
    (alive (update z u (-minusStep z u hn))).card < (alive z).card := by
  rw [update_neg]
  exact plus_alive_card_lt _ _ (support_neg h) _

def probPlus (a b : ℝ) : ℝ := b/(a+b)
lemma probPlus_bounds {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0≤probPlus a b ∧ probPlus a b≤1 := by
  unfold probPlus
  exact ⟨div_nonneg hb.le (by positivity),(div_le_one (by positivity)).mpr (by linarith)⟩

lemma probPlus_centered {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    probPlus a b*a + (1-probPlus a b)*(-b)=0 := by
  unfold probPlus
  field_simp [show a+b≠0 by positivity] <;> ring

#print axioms plus_valid
#print axioms plus_maximal
#print axioms plus_alive_card_lt
#print axioms minus_maximal
#print axioms probPlus_centered
end
end SpielmanGSWGeneral
