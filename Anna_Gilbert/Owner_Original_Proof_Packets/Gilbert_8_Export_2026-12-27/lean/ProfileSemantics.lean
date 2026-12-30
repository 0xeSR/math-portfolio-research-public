import TraceLink
import SlideExact

/-! Q2. The normalized equations act on the sets of actual prescribed
triangles. K caps distances, and the two moving slots are arbitrary. -/
namespace Gilbert.ProfileSemantics
open Gilbert.TraceCaps Gilbert.TraceLink Gilbert.SlideExact Gilbert.IntervalCharge

def Fits (p : State) (x : Slot → ℝ) := ∀ i, p.r i ≤ x i ∧ x i ≤ p.d i
def Metric (x : Slot → ℝ) :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → x i ≤ x j + x k

variable {K w : ℝ} {p q : State} {c : Slot} {x : Slot → ℝ}

lemma third (i c : Slot) (ne : i ≠ c) : other i c ≠ i ∧ other i c ≠ c := by
  fin_cases i <;> fin_cases c <;> simp_all [other]

theorem upper (eq : Equations K p q (.upper c w)) (h : Metric x) :
    Fits q x ↔ Fits p x ∧ x c ≤ w := by
  obtain ⟨_,e⟩ := eq
  constructor
  · intro f
    constructor
    · intro i
      have k := f i
      rw [(e i).1,(e i).2] at k
      split_ifs at k <;> exact ⟨by first | exact k.1 | exact (le_max_left _ _).trans k.1,
        k.2.trans (min_le_left _ _)⟩
    · have a := (f c).2
      rw [(e c).1,if_pos rfl] at a
      exact a.trans (min_le_right _ _)
  · rintro ⟨f,l⟩ i
    rw [(e i).1,(e i).2]
    by_cases d : i = c
    · subst i
      simp only [if_true]
      exact ⟨(f c).1,le_min (f c).2 l⟩
    · obtain ⟨a,b⟩ := third i c d
      rw [if_neg d,if_neg d]
      have s := f (other i c)
      have m := h _ _ _ a b d
      have n := h _ _ _ a.symm d b
      exact ⟨max_le (f i).1 (by linarith),le_min (f i).2 (by linarith)⟩

theorem lower (eq : Equations K p q (.lower c w)) (h : Metric x) :
    Fits q x ↔ Fits p x ∧ w ≤ x c := by
  change ∀ i, _ ∧ _ at eq
  constructor
  · intro f
    constructor
    · intro i
      have k := f i
      rw [(eq i).1,(eq i).2] at k
      split_ifs at k <;> exact ⟨(le_max_left _ _).trans k.1,k.2⟩
    · have a := (f c).1
      rw [(eq c).2,if_pos rfl] at a
      exact (le_max_right _ _).trans a
  · rintro ⟨f,l⟩ i
    rw [(eq i).1,(eq i).2]
    by_cases d : i = c
    · subst i
      rw [if_pos rfl]
      exact ⟨max_le (f c).1 l,(f c).2⟩
    · obtain ⟨a,b⟩ := third i c d
      rw [if_neg d]
      have s := f (other i c)
      have m := h _ _ _ (Ne.symm d) b.symm a.symm
      exact ⟨max_le (f i).1 (by linarith),(f i).2⟩

lemma three (o : Order3) (p : State) (x : Slot → ℝ) :
    Fits p x ↔ (p.r o.z ≤ x o.z ∧ x o.z ≤ p.d o.z) ∧
      (p.r o.x ≤ x o.x ∧ x o.x ≤ p.d o.x) ∧ (p.r o.y ≤ x o.y ∧ x o.y ≤ p.d o.y) := by
  refine ⟨fun h => ⟨h _,h _,h _⟩,?_⟩
  rintro ⟨a,b,c⟩ i
  have := o.xy; have := o.xz; have := o.yz
  rcases (show i = o.z ∨ i = o.x ∨ i = o.y by omega) with rfl|rfl|rfl <;> assumption

def Extension (p : State) (o : Order3) (x : Slot → ℝ) (l h : ℝ) :=
  (p.r o.z ≤ x o.z ∧ x o.z ≤ p.d o.z) ∧
  Joint (x o.z) (x o.x) (x o.y) (p.r o.x) (p.d o.x) (p.r o.y) (p.d o.y) l h

lemma stationary (o : Order3) (tr : Triangle p)
    (hz : p.r o.z ≤ x o.z ∧ x o.z ≤ p.d o.z) :
    Band (p.r o.x) (p.d o.x) (p.r o.y) (p.d o.y) (x o.z) := by
  have a := p.closed _ _ _ o.xz o.xy o.yz.symm
  have b := p.closed _ _ _ o.yz o.xy.symm o.xz.symm
  have c := tr _ _ _ o.xz.symm o.yz.symm o.xy
  exact ⟨by linarith,by linarith,by linarith⟩

theorem slide (o : Order3) (tr : Triangle p) (pos : ∀ i, 0 ≤ p.r i)
    (bound : ∀ i, p.d i ≤ K) (t : Tri (x o.z) (x o.x) (x o.y))
    (cap : ∀ i, x i ≤ K) (lo : 0 ≤ w) (hi : w ≤ K) (keep : Bool)
    (eq : Equations K p q (if keep then .keep o.z w else .remove o.z w)) :
    Fits q x ↔ Extension p o x w (if keep then w else K) := by
  rw [three o q x]
  unfold Extension
  cases keep
  · simp only [Bool.false_eq_true,if_false,Equations] at eq ⊢
    simp only [(eq o.z).1,(eq o.z).2,(eq o.x).1,(eq o.x).2,(eq o.y).1,(eq o.y).2,
      if_neg o.xz,if_neg o.yz]
    apply and_congr_right
    intro hz
    exact (removed t (pos _) (pos _) lo (p.valid _) (p.valid _) (cap _) (cap _)
      (stationary o tr hz) (bound _) (bound _) hi).symm
  · simp only [if_true,Equations] at eq ⊢
    obtain ⟨_,e⟩ := eq
    simp only [(e o.z).1,(e o.z).2,(e o.x).1,(e o.x).2,(e o.y).1,(e o.y).2,
      if_neg o.xz,if_neg o.yz]
    apply and_congr_right
    intro hz
    exact (kept t (pos _) (pos _) lo (p.valid _) (p.valid _) (cap _) (cap _)
      (stationary o tr hz)).symm

end Gilbert.ProfileSemantics
#print axioms Gilbert.ProfileSemantics.upper
#print axioms Gilbert.ProfileSemantics.lower
#print axioms Gilbert.ProfileSemantics.slide
