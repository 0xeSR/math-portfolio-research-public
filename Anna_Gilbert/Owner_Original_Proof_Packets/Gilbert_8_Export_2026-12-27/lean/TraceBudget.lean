import DisjointTraces
namespace Gilbert.TraceBudget
open Finset
open scoped Classical

variable (phase : ℕ → Fin 3) (meet : ℕ → Prop)
def joint (t : ℕ) := meet t ∧ meet (t+1)
def prior (t : ℕ) := ∃ j ≤ t, phase j = phase t ∧ meet j
noncomputable def kind (t : ℕ) : ℕ :=
  if meet t then (if meet (t+1) then 2 else 3)
  else if meet (t+1) then 1 else if prior phase meet t then 4 else 0

structure Rules (E : Finset ℕ) : Prop where
  mono : Monotone phase
  ordinary : ∀ t ∈ E, phase t = phase (t+1)
  common : ∀ i j k, i ≤ j → j ≤ k → phase i = phase k → meet i → meet k → meet j
  gap : ∀ t ∈ E, ∀ u ∈ E, t < u → phase t = phase u →
    ∃ j, t ≤ j ∧ j ≤ u+1 ∧ meet j

variable {phase meet} {E : Finset ℕ}

lemma same (r : Rules phase meet E) {i j k : ℕ} (a : i ≤ j) (b : j ≤ k)
    (c : phase i = phase k) : phase j = phase i :=
  le_antisymm ((r.mono b).trans_eq c.symm) (r.mono a)

lemma repeat_kind (r : Rules phase meet E) {t u : ℕ} (ht : t ∈ E) (hu : u ∈ E)
    (l : t < u) (p : phase t = phase u) (e : kind phase meet t = kind phase meet u) :
    joint meet t ∧ joint meet u := by
  have endp := p.trans (r.ordinary u hu)
  have start := (r.ordinary t ht).symm.trans p
  have a : meet t ↔ meet u := by unfold kind at e; split_ifs at e <;> grind
  have b : meet (t+1) ↔ meet (u+1) := by unfold kind at e; split_ifs at e <;> grind
  by_cases m : meet t
  · have z := r.common t (t+1) u (by omega) l p m (a.mp m)
    exact ⟨⟨m,z⟩,a.mp m,b.mp z⟩
  have n := mt a.mpr m
  have v : ¬ meet (t+1) := fun z => n (r.common (t+1) u (u+1) l (by omega)
    (start.trans (r.ordinary u hu)) z (b.mp z))
  have w := mt b.mpr v
  obtain ⟨j,x,y,h⟩ := r.gap t ht u hu l p
  have hj : j ≤ u := by
    by_contra! d
    exact w (by rwa [← show j = u+1 by omega])
  have pj := same r x y endp
  have pu : prior phase meet u := ⟨j,hj,pj.trans p,h⟩
  have pt : prior phase meet t := by
    by_contra g
    simp [kind,m,n,v,w,pu,g] at e
  obtain ⟨i,hi,k,z⟩ := pt
  exact (m (r.common i t j hi x (k.trans pj.symm) z h)).elim

noncomputable def index (phase : ℕ → Fin 3) (meet : ℕ → Prop) (t : ℕ) :=
  5*(phase t).val + kind phase meet t

lemma collide (r : Rules phase meet E) {t u : ℕ} (ht : t ∈ E) (hu : u ∈ E)
    (l : t < u) (e : index phase meet t = index phase meet u) :
    phase t = phase u ∧ joint meet t ∧ joint meet u := by
  have h (i) : kind phase meet i < 5 := by unfold kind; split_ifs <;> decide
  unfold index at e
  have p : phase t = phase u := by have := h t; have := h u; omega
  exact ⟨p, repeat_kind r ht hu l p (by rw [p] at e; omega)⟩

theorem fifteen (r : Rules phase meet E)
    (few : ∀ t ∈ E, ∀ u ∈ E, t < u → phase t = phase u → joint meet t → ¬joint meet u) :
    E.card ≤ 15 := by
  have i : Set.InjOn (index phase meet) E := by
    intro t ht u hu e
    rcases lt_trichotomy t u with l|l|l
    · obtain ⟨p,x,y⟩ := collide r ht hu l e
      exact (few t ht u hu l p x y).elim
    · exact l
    · obtain ⟨p,x,y⟩ := collide r hu ht l e.symm
      exact (few u hu t ht l p x y).elim
  have s : E.image (index phase meet) ⊆ range 15 := by
    intro z hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    rw [mem_range,index]
    unfold kind; split_ifs <;> omega
  simpa [card_image_of_injOn i] using card_le_card s

end Gilbert.TraceBudget
#print axioms Gilbert.TraceBudget.fifteen
