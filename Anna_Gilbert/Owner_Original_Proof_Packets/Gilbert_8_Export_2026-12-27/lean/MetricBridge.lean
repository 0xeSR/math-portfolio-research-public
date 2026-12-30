import BoundedCut
import SPExact

/-! From the graph walk criterion to the pseudometric used by the interval
algorithm, and back. A finite upper cutoff handles disconnected graphs. -/
namespace Gilbert.MetricBridge
open Gilbert.Cut Gilbert.Glue
open Finset

variable {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ)

def lengths (L : ℝ) (x y : V) : Set ℝ :=
  {t | t = L ∨ ∃ p : G.Walk x y, t = walkWeight w p}

lemma walk_nonneg (hw : ∀ e, 0 ≤ w e) {x y : V} (p : G.Walk x y) :
    0 ≤ walkWeight w p := by
  induction p with
  | nil => simp [walkWeight]
  | @cons a b c h p ih =>
    simpa [walkWeight] using add_nonneg (hw s(a,b)) ih

theorem extension [Fintype V] (hw : ∀ e, 0 ≤ w e) (ok : Consistent G w) :
    ∃ d : V → V → ℝ, PM univ d ∧ ∀ x y, G.Adj x y → d x y = w s(x,y) := by
  classical
  let L := ∑ e : Sym2 V, w e
  have nonneg : 0 ≤ L := sum_nonneg fun i _ => hw i
  have top : ∀ e, w e ≤ L := fun e => single_le_sum (fun i _ => hw i) (mem_univ e)
  let d := fun x y => sInf (lengths G w L x y)
  have low : ∀ x y t, t ∈ lengths G w L x y → 0 ≤ t := by
    rintro x y t (rfl|⟨p,rfl⟩)
    · exact nonneg
    · exact walk_nonneg G w hw p
  have lower : ∀ x y a, a ≤ L → (∀ p : G.Walk x y, a ≤ walkWeight w p) → a ≤ d x y := by
    intro x y a aL hp
    apply le_csInf (show (lengths G w L x y).Nonempty from ⟨L,Or.inl rfl⟩)
    rintro t (rfl|⟨p,rfl⟩)
    · exact aL
    · exact hp p
  have bound : ∀ x y, BddBelow (lengths G w L x y) := fun x y => ⟨0,low x y⟩
  have cap : ∀ x y, d x y ≤ L := fun x y => csInf_le (bound x y) (Or.inl rfl)
  have walks : ∀ {x y}, ∀ p : G.Walk x y, d x y ≤ walkWeight w p :=
    fun {x y} p => csInf_le (bound x y) (Or.inr ⟨p,rfl⟩)
  have pos : ∀ x y, 0 ≤ d x y :=
    fun x y => lower x y 0 nonneg (fun p => walk_nonneg G w hw p)
  have rev : ∀ x y, d y x ≤ d x y := by
    intro x y
    apply lower x y _ (cap _ _)
    intro p
    simpa [walkWeight] using walks p.reverse
  refine ⟨d,⟨?_,?_,?_⟩,?_⟩
  · intro x _
    exact le_antisymm (by simpa [walkWeight] using walks (SimpleGraph.Walk.nil : G.Walk x x)) (pos _ _)
  · intro x _ y _
    exact le_antisymm (rev y x) (rev x y)
  · intro x _ y _ z _
    apply sub_le_iff_le_add.mp
    apply lower x y _ (by linarith [cap x z,pos y z])
    intro p
    have k : d x z - walkWeight w p ≤ d y z := by
      apply lower y z _ (by linarith [cap x z, walk_nonneg G w hw p])
      intro q
      have a : d x z ≤ walkWeight w p + walkWeight w q := by
        simpa [walkWeight] using walks (p.append q)
      linarith
    linarith
  · intro x y adj
    apply le_antisymm
    · simpa [walkWeight] using walks (SimpleGraph.Walk.cons adj .nil)
    · exact lower x y _ (top _) (ok x y adj)

theorem restrict_pm [Fintype V] (d : V → V → ℝ) (pm : PM univ d)
    (eq : ∀ x y, G.Adj x y → d x y = w s(x,y)) : Consistent G w := by
  have le : ∀ {x y}, ∀ p : G.Walk x y, d x y ≤ walkWeight w p := by
    intro x y p
    induction p with
    | nil => simp [pm.zero _ (mem_univ _),walkWeight]
    | @cons a b c h p ih =>
      have t := pm.tri a (mem_univ _) b (mem_univ _) c (mem_univ _)
      rw [eq a b h] at t
      simpa [walkWeight] using t.trans (add_le_add le_rfl ih)
  intro x y adj p
  rw [← eq x y adj]
  exact le p

theorem consistent_iff [Fintype V] (hw : ∀ e, 0 ≤ w e) :
    Consistent G w ↔ ∃ d : V → V → ℝ, PM univ d ∧ ∀ x y, G.Adj x y → d x y = w s(x,y) :=
  ⟨extension G w hw,fun ⟨d,h,k⟩ => restrict_pm G w d h k⟩

variable [DecidableEq V]
noncomputable def floorOne (d : V → V → ℝ) (x y : V) : ℝ :=
  if x = y then 0 else max 1 (d x y)

theorem floor_metric (S : Finset V) (d : V → V → ℝ) (pm : PM S d) :
    PM S (floorOne d) ∧ (∀ x y, x ≠ y → 1 ≤ floorOne d x y) ∧
      (∀ x ∈ S, ∀ y ∈ S, d x y ≤ floorOne d x y) := by
  have ge : ∀ x ∈ S, ∀ y ∈ S, d x y ≤ floorOne d x y := by
    intro x hx y _
    by_cases e : x=y
    · subst y; simp [floorOne,pm.zero x hx]
    · simp [floorOne,e]
  have pos : ∀ x y, x ≠ y → 1 ≤ floorOne d x y := by
    intro x y h
    simp [floorOne,h]
  have nn : ∀ x y, 0 ≤ floorOne d x y := by
    intro x y
    by_cases e : x=y
    · simp [floorOne,e]
    · exact le_trans zero_le_one (pos x y e)
  refine ⟨⟨fun x _ => by simp [floorOne],?_,?_⟩,pos,ge⟩
  · intro x hx y hy
    simp only [floorOne,pm.symm x hx y hy,eq_comm (a:=x) (b:=y)]
  · intro x hx y hy z hz
    by_cases e : x=z
    · rw [floorOne,if_pos e]
      exact add_nonneg (nn _ _) (nn _ _)
    rw [floorOne,if_neg e]
    apply max_le
    · by_cases h : x=y
      · subst y; exact (pos x z e).trans (le_add_of_nonneg_left (nn x x))
      · exact (pos x y h).trans (le_add_of_nonneg_right (nn y z))
    · exact (pm.tri x hx y hy z hz).trans (add_le_add (ge x hx y hy) (ge y hy z hz))

theorem floor_fixed (d : V → V → ℝ) {x y : V} (ne : x ≠ y) {a : ℝ}
    (ha : 1 ≤ a) (fixed : d x y = a) : floorOne d x y = a := by
  rw [floorOne,if_neg ne,fixed,max_eq_right ha]

end Gilbert.MetricBridge
#print axioms Gilbert.MetricBridge.consistent_iff
#print axioms Gilbert.MetricBridge.floor_metric
#print axioms Gilbert.MetricBridge.floor_fixed
