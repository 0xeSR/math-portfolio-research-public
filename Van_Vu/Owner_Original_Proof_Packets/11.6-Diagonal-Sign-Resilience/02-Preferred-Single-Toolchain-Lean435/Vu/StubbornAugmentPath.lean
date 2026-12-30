module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find
public import Vu.PortSupport

@[expose] public section

/-!
# Finite augmenting paths for the 11.6 vector-packing argument

The path construction uses arbitrary directed relations, with a
natural-indexed sequence only constrained through its length.
-/
namespace Vu.StubbornAugmentPath

variable {E : Type*}

/-- A directed path of exactly l edges from a source to a sink. -/
def Path (edge : E → E → Prop) (src sink : E → Prop)
    (l : ℕ) (p : ℕ → E) : Prop :=
  src (p 0) ∧ sink (p l) ∧ ∀ i, i < l → edge (p i) (p (i+1))

/-- Reachability allows any finite length, including zero. -/
def Reaches (edge : E → E → Prop) (src : E → Prop) (x : E) : Prop :=
  ∃ l p, Path edge src (fun y => y = x) l p

theorem reaches_source {edge : E → E → Prop} {src : E → Prop} {x : E}
    (hx : src x) : Reaches edge src x := by
  exact ⟨0, fun _ => x, hx, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩

theorem reaches_step {edge : E → E → Prop} {src : E → Prop} {x y : E}
    (hx : Reaches edge src x) (hxy : edge x y) : Reaches edge src y := by
  obtain ⟨l,p,hs,he,hp⟩ := hx
  let q := fun i : ℕ => if i ≤ l then p i else y
  refine ⟨l+1,q,?_,?_,?_⟩
  · simpa [q] using hs
  · have h : ¬ l+1 ≤ l := by omega
    simp [q,h]
  · intro i hi
    by_cases h : i < l
    · simpa [q, show i ≤ l by omega, show i+1 ≤ l by omega] using hp i h
    · have hil : i = l := by omega
      subst i
      simpa [q, show ¬ l+1 ≤ l by omega, he] using hxy

/-- A shortcut strictly skipping one or more vertices yields a
shorter source-to-sink path. -/
theorem shorten {edge : E → E → Prop} {src sink : E → Prop}
    {l a b : ℕ} {p : ℕ → E}
    (hp : Path edge src sink l p)
    (hab : a+1 < b) (hbl : b ≤ l) (hshortcut : edge (p a) (p b)) :
    ∃ l' p', l' < l ∧ Path edge src sink l' p' := by
  let gap := b-a-1
  let l' := l-gap
  let q := fun i : ℕ => if i ≤ a then p i else p (i+gap)
  have hg : 0 < gap := by dsimp [gap]; omega
  have hla : a < l' := by dsimp [l',gap]; omega
  have hl : l' < l := by dsimp [l',gap] at *; omega
  refine ⟨l',q,hl,?_,?_,?_⟩
  · simpa [q] using hp.1
  · have he : l'+gap=l := by dsimp [l',gap]; omega
    simpa [q, show ¬ l' ≤ a by omega, he] using hp.2.1
  · intro i hi
    by_cases hia : i < a
    · have h : i < l := by omega
      simpa [q, show i ≤ a by omega, show i+1 ≤ a by omega] using hp.2.2 i h
    · by_cases hie : i=a
      · subst i
        have he : a+1+gap=b := by dsimp [gap]; omega
        simpa [q, show ¬ a+1 ≤ a by omega, he] using hshortcut
      · have hgt : a < i := by omega
        have hi' : i+gap < l := by dsimp [l'] at hi; omega
        simpa [q, show ¬ i ≤ a by omega, show ¬ i+1 ≤ a by omega,
          Nat.add_right_comm i 1 gap] using hp.2.2 (i+gap) hi'

/-- A shortest augmentation has no earlier sink, repeated vertices,
or directed shortcut between nonconsecutive path vertices. -/
structure ShortestPath (edge : E → E → Prop) (src sink : E → Prop) where
  len : ℕ
  node : ℕ → E
  path : Path edge src sink len node
  noEarlySink : ∀ i, i < len → ¬ sink (node i)
  injectiveTo : ∀ i j, i ≤ len → j ≤ len → node i = node j → i=j
  noShortcut : ∀ i j, i+1 < j → j ≤ len → ¬ edge (node i) (node j)

theorem shortest_path {edge : E → E → Prop} {src sink : E → Prop}
    (h : ∃ l p, Path edge src sink l p) :
    Nonempty (ShortestPath edge src sink) := by
  classical
  let l := Nat.find h
  obtain ⟨p,hp⟩ := Nat.find_spec h
  have hmin : ∀ n < l, ¬ ∃ q, Path edge src sink n q := by
    intro n hn
    exact Nat.find_min h hn
  have hearly : ∀ i, i<l → ¬ sink (p i) := by
    intro i hi hsi
    exact hmin i hi ⟨p,hp.1,hsi,fun j hj => hp.2.2 j (by omega)⟩
  have hnoshort : ∀ i j, i+1<j → j≤l → ¬ edge (p i) (p j) := by
    intro i j hij hj he
    obtain ⟨l',q,hl',hq⟩ := shorten hp hij hj he
    exact hmin l' hl' ⟨q,hq⟩
  have hinj : ∀ i j, i≤l → j≤l → p i = p j → i=j := by
    have hdistinct : ∀ i j, i<j → j≤l → p i ≠ p j := by
      intro i j hij hj he
      by_cases hje : j=l
      · subst j
        exact hearly i hij (he ▸ hp.2.1)
      · have hjl : j<l := by omega
        have hs := hp.2.2 j hjl
        rw [← he] at hs
        exact hnoshort i (j+1) (by omega) (by omega) hs
    intro i j hi hj he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdistinct i j hlt hj he
    · exact hdistinct j i hgt hi he.symm
  exact ⟨⟨l,p,hp,hearly,hinj,hnoshort⟩⟩

section Label

variable {B : Type*} {edge : E → E → Prop} {src sink : E → Prop}

/-- Every nonterminal vertex receives the former label of its
successor. The terminal obtains a new label, and all other
indices keep their old label. -/
noncomputable def shiftedLabel (P : ShortestPath edge src sink)
    (f : E → Option B) (b : B) (x : E) : Option B :=
  open Classical in
  if h : ∃ i, i < P.len ∧ P.node i = x then f (P.node (Classical.choose h + 1))
  else if x = P.node P.len then some b else f x

theorem shifted_predecessor (P : ShortestPath edge src sink)
    (f : E → Option B) (b : B) (i : ℕ) (hi : i<P.len) :
    shiftedLabel P f b (P.node i) = f (P.node (i+1)) := by
  classical
  have h : ∃ j, j<P.len ∧ P.node j=P.node i := ⟨i,hi,rfl⟩
  unfold shiftedLabel
  rw [dif_pos h]
  have he := Classical.choose_spec h
  have hj : Classical.choose h=i :=
    P.injectiveTo _ _ (by omega) (by omega) he.2
  rw [hj]

theorem shifted_terminal (P : ShortestPath edge src sink)
    (f : E → Option B) (b : B) :
    shiftedLabel P f b (P.node P.len) = some b := by
  classical
  have h : ¬ ∃ j, j<P.len ∧ P.node j=P.node P.len := by
    rintro ⟨j,hj,he⟩
    have := P.injectiveTo j P.len (by omega) le_rfl he
    omega
  simp [shiftedLabel,h]

theorem shifted_outside (P : ShortestPath edge src sink)
    (f : E → Option B) (b : B) (x : E)
    (hx : ∀ i, i≤P.len → P.node i ≠ x) :
    shiftedLabel P f b x = f x := by
  classical
  have h : ¬ ∃ j, j<P.len ∧ P.node j=x := by
    rintro ⟨j,hj,he⟩
    exact hx j (by omega) he
  simp [shiftedLabel,h,(hx P.len le_rfl).symm]

theorem shifted_assigned_iff (P : ShortestPath edge src sink)
    (f : E → Option B) (b : B) (x : E)
    (hnext : ∀ i, i<P.len → f (P.node (i+1)) ≠ none) :
    shiftedLabel P f b x ≠ none ↔ f x ≠ none ∨ x=P.node 0 := by
  classical
  by_cases hx : ∃ i, i≤P.len ∧ P.node i=x
  · obtain ⟨i,hi,rfl⟩ := hx
    have hnew : shiftedLabel P f b (P.node i) ≠ none := by
      by_cases h : i<P.len
      · rw [shifted_predecessor P f b i h]
        exact hnext i h
      · have he : i=P.len := by omega
        subst i
        simp [shifted_terminal]
    have hold : f (P.node i) ≠ none ∨ P.node i=P.node 0 := by
      cases i with
      | zero => exact Or.inr rfl
      | succ i => exact Or.inl (hnext i (by omega))
    exact iff_of_true hnew hold
  · have hout : ∀ i, i≤P.len → P.node i ≠ x := by
      intro i hi he
      exact hx ⟨i,hi,he⟩
    rw [shifted_outside P f b x hout]
    exact (or_iff_left (hout 0 (Nat.zero_le _)).symm).symm

/-- A shortest augmenting path increases occupied cardinality by
one if its start was unassigned and every successor assigned. -/
theorem shifted_occupancy [Fintype E] [DecidableEq E] [DecidableEq B]
    (P : ShortestPath edge src sink)
    (f : E → Option B) (b : B)
    (hstart : f (P.node 0)=none)
    (hnext : ∀ i, i<P.len → f (P.node (i+1)) ≠ none) :
    (Finset.univ.filter (fun x => shiftedLabel P f b x ≠ none)).card =
      (Finset.univ.filter (fun x => f x ≠ none)).card+1 := by
  classical
  have hset : Finset.univ.filter (fun x => shiftedLabel P f b x ≠ none) =
      insert (P.node 0) (Finset.univ.filter (fun x => f x ≠ none)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [shifted_assigned_iff P f b x hnext, or_comm]
  rw [hset, Finset.card_insert_of_notMem]
  simp [hstart]


/-- The former vertex at a targeted occupied slot is replaced by
its predecessor in the augmentation; other slots are unchanged. -/
noncomputable def replacedVertex (P : ShortestPath edge src sink) (x : E) : E :=
  open Classical in
  if h : ∃ i, i < P.len ∧ P.node (i+1) = x then P.node (Classical.choose h)
  else x

theorem replaced_target (P : ShortestPath edge src sink) (i : ℕ) (hi : i<P.len) :
    replacedVertex P (P.node (i+1)) = P.node i := by
  classical
  have h : ∃ j, j<P.len ∧ P.node (j+1)=P.node (i+1) := ⟨i,hi,rfl⟩
  unfold replacedVertex
  rw [dif_pos h]
  have he := Classical.choose_spec h
  have hj := P.injectiveTo _ _ (by omega) (by omega) he.2
  have : Classical.choose h=i := by omega
  rw [this]

theorem replaced_nontarget (P : ShortestPath edge src sink) (x : E)
    (hx : ¬ ∃ i, i<P.len ∧ P.node (i+1)=x) :
    replacedVertex P x=x := by
  classical
  simp [replacedVertex,hx]

/-- Any previously assigned vertex that is not a target is entirely
outside the path, since the initial vertex was unassigned. -/
theorem assigned_nontarget_outside (P : ShortestPath edge src sink)
    (f : E → Option B) (hstart : f (P.node 0)=none) (x : E)
    (hx : f x ≠ none) (hnot : ¬ ∃ i, i<P.len ∧ P.node (i+1)=x) :
    ∀ i, i≤P.len → P.node i≠x := by
  intro i hi he
  cases i with
  | zero => exact hx (he ▸ hstart)
  | succ i => exact hnot ⟨i,by omega,he⟩

theorem replaced_keeps_label (P : ShortestPath edge src sink)
    (f : E → Option B) (b j : B) (hstart : f (P.node 0)=none)
    (x : E) (hx : f x = some j) :
    shiftedLabel P f b (replacedVertex P x) = some j := by
  classical
  by_cases h : ∃ i, i<P.len ∧ P.node (i+1)=x
  · obtain ⟨i,hi,rfl⟩ := h
    rw [replaced_target P i hi, shifted_predecessor P f b i hi]
    exact hx
  · rw [replaced_nontarget P x h]
    rw [shifted_outside P f b x (assigned_nontarget_outside P f hstart x (by simp [hx]) h)]
    exact hx

theorem replaced_injOn_assigned (P : ShortestPath edge src sink)
    (f : E → Option B) (hstart : f (P.node 0)=none) :
    Set.InjOn (replacedVertex P) {x | f x ≠ none} := by
  classical
  intro x hx y hy he
  change f x ≠ none at hx
  change f y ≠ none at hy
  by_cases hxt : ∃ i, i<P.len ∧ P.node (i+1)=x
  · obtain ⟨i,hi,rfl⟩ := hxt
    by_cases hyt : ∃ j, j<P.len ∧ P.node (j+1)=y
    · obtain ⟨j,hj,rfl⟩ := hyt
      rw [replaced_target P i hi, replaced_target P j hj] at he
      have := P.injectiveTo i j (by omega) (by omega) he
      subst j
      rfl
    · rw [replaced_target P i hi, replaced_nontarget P y hyt] at he
      exact (assigned_nontarget_outside P f hstart y hy hyt i (by omega) he).elim
  · by_cases hyt : ∃ j, j<P.len ∧ P.node (j+1)=y
    · obtain ⟨j,hj,rfl⟩ := hyt
      rw [replaced_nontarget P x hxt, replaced_target P j hj] at he
      exact (assigned_nontarget_outside P f hstart x hx hxt j (by omega) he.symm).elim
    · simpa only [replaced_nontarget P x hxt, replaced_nontarget P y hyt] using he

theorem terminal_not_replaced (P : ShortestPath edge src sink)
    (f : E → Option B) (hstart : f (P.node 0)=none) (x : E)
    (hx : f x ≠ none) : replacedVertex P x ≠ P.node P.len := by
  classical
  by_cases ht : ∃ i, i<P.len ∧ P.node (i+1)=x
  · obtain ⟨i,hi,rfl⟩ := ht
    rw [replaced_target P i hi]
    intro he
    have := P.injectiveTo i P.len (by omega) le_rfl he
    omega
  · rw [replaced_nontarget P x ht]
    exact (assigned_nontarget_outside P f hstart x hx ht P.len le_rfl).symm

/-- The new fiber at label j consists exactly of the simultaneous
replacements of its old slots, plus the terminal if its new label
is j. The terminal is not a replacement image of an assigned slot. -/
theorem shifted_fiber_iff (P : ShortestPath edge src sink)
    (f : E → Option B) (b j : B) (hstart : f (P.node 0)=none) (x : E) :
    shiftedLabel P f b x=some j ↔
      (∃ y, f y=some j ∧ replacedVertex P y=x) ∨ (x=P.node P.len ∧ b=j) := by
  classical
  constructor
  · intro hx
    by_cases hpred : ∃ i, i<P.len ∧ P.node i=x
    · obtain ⟨i,hi,rfl⟩ := hpred
      rw [shifted_predecessor P f b i hi] at hx
      exact Or.inl ⟨P.node (i+1),hx,replaced_target P i hi⟩
    · by_cases he : x=P.node P.len
      · subst x
        rw [shifted_terminal] at hx
        exact Or.inr ⟨rfl,Option.some.inj hx⟩
      · have hout : ∀ i, i≤P.len → P.node i≠x := by
          intro i hi hei
          by_cases hil : i<P.len
          · exact hpred ⟨i,hil,hei⟩
          · have : i=P.len := by omega
            subst i
            exact he hei.symm
        rw [shifted_outside P f b x hout] at hx
        have hnt : ¬ ∃ i, i<P.len ∧ P.node (i+1)=x := by
          rintro ⟨i,hi,hei⟩
          exact hout (i+1) (by omega) hei
        exact Or.inl ⟨x,hx,replaced_nontarget P x hnt⟩
  · rintro (⟨y,hy,rfl⟩ | ⟨rfl,rfl⟩)
    · exact replaced_keeps_label P f b j hstart y hy
    · exact shifted_terminal P f b

end Label

#print axioms reaches_source
#print axioms reaches_step
#print axioms shorten
#print axioms shortest_path
#print axioms shifted_occupancy
#print axioms replaced_injOn_assigned
#print axioms terminal_not_replaced
#print axioms shifted_fiber_iff

end Vu.StubbornAugmentPath
