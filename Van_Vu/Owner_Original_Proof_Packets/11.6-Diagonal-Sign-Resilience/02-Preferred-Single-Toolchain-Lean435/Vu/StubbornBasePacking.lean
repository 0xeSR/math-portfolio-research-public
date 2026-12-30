module

public import Vu.StubbornVectorPacking
public import Vu.StubbornAugmentPath
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.Fintype.Lattice
@[expose] public section

/-!
# Finite linear base packing, from shortest augmentation

All labels index disjoint independent families. The old fibers are
finite, and the exchange relation is given by nonzero coordinates of
a predecessor in the old independent family. The shortest path
module provides the combinatorial replacement and exact occupancy
identities.
-/

namespace Vu.StubbornBasePacking

open scoped BigOperators
open Matrix Vu.StubbornVectorPacking Vu.StubbornAugmentPath

variable {E K V : Type*} [Fintype E] [DecidableEq E]
    [Field K] [AddCommGroup V] [Module K V]

variable {s : ℕ}

/-- Finite independent families represented by disjoint label fibers. -/
def fiber (f : E → Option (Fin s)) (j : Fin s) : Finset E :=
  Finset.univ.filter (fun x => f x=some j)

@[simp] theorem mem_fiber {f : E → Option (Fin s)} {j : Fin s} {x : E} :
    x∈fiber f j ↔ f x=some j := by simp [fiber]

def familySpan (v : E → V) (f : E → Option (Fin s)) (j : Fin s) : Submodule K V :=
  Submodule.span K (v '' (fiber f j : Set E))

def valid (v : E → V) (f : E → Option (Fin s)) : Prop :=
  ∀ j, LinearIndepOn K v (fiber f j : Set E)

def occupancy (f : E → Option (Fin s)) : ℕ :=
  (Finset.univ.filter (fun x => f x≠none)).card

theorem exists_coords (v : E → V) (f : E → Option (Fin s)) (j : Fin s)
    (x : E) (hx : v x∈familySpan (K:=K) v f j) :
    ∃ c : {y // y∈fiber f j} → K, ∑ y, c y • v y = v x := by
  classical
  have he : Set.range (fun y : {y // y∈fiber f j} => v y) = v '' (fiber f j : Set E) := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
  rw [familySpan, ← he, ← Fintype.range_linearCombination] at hx
  obtain ⟨c,hc⟩ := hx
  exact ⟨c,by simpa only [Fintype.linearCombination_apply] using hc⟩

noncomputable def coords (v : E → V) (f : E → Option (Fin s)) (j : Fin s)
    (x : E) (hx : v x∈familySpan (K:=K) v f j) : {y // y∈fiber f j} → K :=
  Classical.choose (exists_coords v f j x hx)

theorem coords_spec (v : E → V) (f : E → Option (Fin s)) (j : Fin s)
    (x : E) (hx : v x∈familySpan (K:=K) v f j) :
    ∑ y, coords v f j x hx y • v y = v x :=
  Classical.choose_spec (exists_coords v f j x hx)

def source (f : E → Option (Fin s)) (x : E) : Prop := f x=none

def sink (v : E → V) (f : E → Option (Fin s)) (x : E) : Prop :=
  ∃ j, v x∉familySpan (K:=K) v f j

def exchange (v : E → V) (f : E → Option (Fin s)) (x y : E) : Prop :=
  ∃ j, ∃ hy : y∈fiber f j, x∉fiber f j ∧
    ∃ hx : v x∈familySpan (K:=K) v f j, coords v f j x hx ⟨y,hy⟩≠0

/-- A general block-triangular matrix with diagonal blocks diagonal
and each diagonal entry nonzero has nonzero determinant. -/
theorem block_diag_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (level : ι → ℕ)
    (htri : ∀ i j, level j<level i → A i j=0)
    (hsame : ∀ i j, level i=level j → i≠j → A i j=0)
    (hdiag : ∀ i, A i i≠0) : A.det≠0 := by
  classical
  have ht : A.BlockTriangular level := fun {_ _} h => htri _ _ h
  rw [ht.det]
  apply Finset.prod_ne_zero_iff.mpr
  intro a _
  have hm : A.toSquareBlock level a = Matrix.diagonal (fun i : {i // level i=a} => A i i) := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [Matrix.toSquareBlock_def]
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact hsame i j (i.property.trans j.property.symm) (fun he => hij (Subtype.ext he))
  rw [hm, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdiag i)

section Augment

variable (v : E → V) (f : E → Option (Fin s))
abbrev AugPath := ShortestPath (exchange (K:=K) v f) (source f) (sink (K:=K) v f)

theorem pred_span (P : AugPath (K:=K) v f) (i : ℕ) (hi : i<P.len) (j : Fin s) :
    v (P.node i)∈familySpan (K:=K) v f j := by
  classical
  by_contra h
  exact P.noEarlySink i hi ⟨j,h⟩

theorem path_start (P : AugPath (K:=K) v f) : f (P.node 0)=none := P.path.1

theorem path_successor_assigned (P : AugPath (K:=K) v f) (i : ℕ) (hi : i<P.len) :
    f (P.node (i+1))≠none := by
  obtain ⟨j,hy,_⟩ := P.path.2.2 i hi
  have hf := mem_fiber.mp hy
  simp [hf]

theorem path_exchange_coords (P : AugPath (K:=K) v f) (i : ℕ)
    (hi : i<P.len) (j : Fin s) (x : {y // y∈fiber f j})
    (hx : P.node (i+1) = (x : E)) :
    P.node i∉fiber f j ∧
      coords v f j (P.node i) (pred_span v f P i hi j) x ≠ 0 := by
  obtain ⟨j',hy,hnot,hspan,hcoeff⟩ := P.path.2.2 i hi
  have he : j'=j := Option.some.inj ((mem_fiber.mp hy).symm.trans
    (hx.symm ▸ mem_fiber.mp x.property))
  subst j'
  refine ⟨hnot,?_⟩
  have hsub : (⟨P.node (i+1),hy⟩ : {y // y∈fiber f j}) = x := Subtype.ext hx
  simpa only [hsub] using hcoeff

/-- The coordinate vector of a replacement in the old family. -/
noncomputable def replacementCoords (P : AugPath (K:=K) v f) (j : Fin s)
    (x : {y // y∈fiber f j}) : {y // y∈fiber f j} → K :=
  open Classical in
  if h : ∃ i, i<P.len ∧ P.node (i+1)=(x : E) then
    coords v f j (P.node (Classical.choose h))
      (pred_span v f P _ (Classical.choose_spec h).1 j)
  else Pi.single x 1

theorem replacementCoords_target (P : AugPath (K:=K) v f) (j : Fin s)
    (x : {y // y∈fiber f j}) (i : ℕ) (hi : i<P.len)
    (hx : P.node (i+1)=(x : E)) :
    replacementCoords v f P j x = coords v f j (P.node i) (pred_span v f P i hi j) := by
  classical
  have h : ∃ a, a<P.len ∧ P.node (a+1)=(x : E) := ⟨i,hi,hx⟩
  unfold replacementCoords
  rw [dif_pos h]
  have he := Classical.choose_spec h
  have hpos := P.injectiveTo (Classical.choose h+1) (i+1)
    (by omega) (by omega) (he.2.trans hx.symm)
  have hi' : Classical.choose h=i := by omega
  subst i
  rfl

theorem replacementCoords_nontarget (P : AugPath (K:=K) v f) (j : Fin s)
    (x : {y // y∈fiber f j})
    (hx : ¬ ∃ i, i<P.len ∧ P.node (i+1)=(x : E)) :
    replacementCoords v f P j x = Pi.single x 1 := by
  classical
  simp [replacementCoords,hx]

theorem replacementCoords_spec (P : AugPath (K:=K) v f) (j : Fin s)
    (x : {y // y∈fiber f j}) :
    ∑ y, replacementCoords v f P j x y • v y = v (replacedVertex P x) := by
  classical
  by_cases h : ∃ i, i<P.len ∧ P.node (i+1)=(x : E)
  · obtain ⟨i,hi,hx⟩ := h
    rw [replacementCoords_target v f P j x i hi hx, coords_spec]
    rw [← hx, replaced_target P i hi]
  · rw [replacementCoords_nontarget v f P j x h, replaced_nontarget P x h]
    change Fintype.linearCombination K (fun y : {y // y∈fiber f j} => v y)
      (Pi.single x 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul]

/-- Untouched occupied slots have level zero; targets have their
positive path position as level. -/
noncomputable def level (P : AugPath (K:=K) v f) (x : E) : ℕ :=
  open Classical in
  if h : ∃ i, i<P.len ∧ P.node (i+1)=x then Classical.choose h+1 else 0

theorem level_target (P : AugPath (K:=K) v f) (i : ℕ) (hi : i<P.len) (x : E)
    (hx : P.node (i+1)=x) : level v f P x=i+1 := by
  classical
  have h : ∃ a, a<P.len ∧ P.node (a+1)=x := ⟨i,hi,hx⟩
  unfold level
  rw [dif_pos h]
  have he := Classical.choose_spec h
  exact P.injectiveTo _ _ (by omega) (by omega) (he.2.trans hx.symm)

theorem level_nontarget (P : AugPath (K:=K) v f) (x : E)
    (hx : ¬ ∃ i, i<P.len ∧ P.node (i+1)=x) : level v f P x=0 := by
  classical
  simp [level,hx]

/-- The exact simultaneous coordinate matrix is block-triangular
by path position and has nonzero diagonal. -/
theorem replacement_det_ne_zero (P : AugPath (K:=K) v f) (j : Fin s) :
    let C : Matrix {y // y∈fiber f j} {y // y∈fiber f j} K :=
      fun y x => replacementCoords v f P j x y
    C.det ≠ 0 := by
  classical
  dsimp only
  let C : Matrix {y // y∈fiber f j} {y // y∈fiber f j} K :=
    fun y x => replacementCoords v f P j x y
  change C.det ≠ 0
  apply block_diag_det_ne_zero C (fun x => level v f P x)
  · intro y x hxy
    change replacementCoords v f P j x y = 0
    by_cases hxt : ∃ i, i<P.len ∧ P.node (i+1)=(x : E)
    · obtain ⟨i,hi,hxi⟩ := hxt
      rw [level_target v f P i hi x hxi] at hxy
      by_cases hyt : ∃ a, a<P.len ∧ P.node (a+1)=(y : E)
      · obtain ⟨a,ha,hya⟩ := hyt
        rw [level_target v f P a ha y hya] at hxy
        rw [replacementCoords_target v f P j x i hi hxi]
        by_contra hcoeff
        have hp := (path_exchange_coords v f P i hi j x hxi).1
        have hedge : exchange (K:=K) v f (P.node i) (P.node (a+1)) := by
          rw [hya]
          exact ⟨j,y.property,hp,pred_span v f P i hi j,hcoeff⟩
        exact P.noShortcut i (a+1) (by omega) (by omega) hedge
      · rw [level_nontarget v f P y hyt] at hxy
        omega
    · rw [replacementCoords_nontarget v f P j x hxt]
      have hne : y≠x := by
        intro he
        subst y
        exact (lt_irrefl _ hxy)
      simp [Pi.single_apply,Ne.symm hne]
  · intro y x he hne
    change replacementCoords v f P j x y = 0
    by_cases hxt : ∃ i, i<P.len ∧ P.node (i+1)=(x : E)
    · obtain ⟨i,hi,hxi⟩ := hxt
      rw [level_target v f P i hi x hxi] at he
      by_cases hyt : ∃ a, a<P.len ∧ P.node (a+1)=(y : E)
      · obtain ⟨a,ha,hya⟩ := hyt
        rw [level_target v f P a ha y hya] at he
        have : a=i := by omega
        subst a
        exact (hne (Subtype.ext (hya.symm.trans hxi))).elim
      · rw [level_nontarget v f P y hyt] at he
        omega
    · rw [replacementCoords_nontarget v f P j x hxt]
      simp [Pi.single_apply,Ne.symm hne]
  · intro x
    change replacementCoords v f P j x x ≠ 0
    by_cases hxt : ∃ i, i<P.len ∧ P.node (i+1)=(x : E)
    · obtain ⟨i,hi,hxi⟩ := hxt
      rw [replacementCoords_target v f P j x i hi hxi]
      exact (path_exchange_coords v f P i hi j x hxi).2
    · rw [replacementCoords_nontarget v f P j x hxt]
      simp


/-- The family of replaced occupied slots is independent and has
exactly the old span. -/
theorem replacement_family (P : AugPath (K:=K) v f)
    (hv : valid (K:=K) v f) (j : Fin s) :
    let T := Set.range (fun x : {y // y∈fiber f j} => replacedVertex P x)
    LinearIndepOn K v T ∧ Submodule.span K (v '' T) = familySpan (K:=K) v f j := by
  classical
  let C : Matrix {y // y∈fiber f j} {y // y∈fiber f j} K :=
    fun y x => replacementCoords v f P j x y
  have hdet : C.det≠0 := replacement_det_ne_zero v f P j
  have hI : LinearIndependent K (fun x : {y // y∈fiber f j} => v x) := hv j
  have h := coordinate_change (fun x : {y // y∈fiber f j} => v x) hI C hdet
  let g := fun x : {y // y∈fiber f j} => replacedVertex P x
  have he : (fun x => ∑ y, C y x • v y) = v ∘ g := by
    funext x
    exact replacementCoords_spec v f P j x
  rw [he] at h
  have hg : Function.Injective g := by
    intro x y heq
    apply Subtype.ext
    apply replaced_injOn_assigned P f (path_start v f P)
    · change f x ≠ none
      simp [mem_fiber.mp x.property]
    · change f y ≠ none
      simp [mem_fiber.mp y.property]
    · exact heq
  refine ⟨(linearIndepOn_range_iff hg v).mpr h.1,?_⟩
  rw [← Set.range_comp]
  refine h.2.trans ?_
  unfold familySpan
  congr 1
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,x.property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩

/-- Adding the terminal vertex to a chosen sink family preserves
independence. The other label fibers are just the simultaneous
replacements, with unchanged independent span. -/
theorem augment_valid (P : AugPath (K:=K) v f) (hv : valid (K:=K) v f)
    (b : Fin s) (hb : v (P.node P.len)∉familySpan (K:=K) v f b) :
    valid (K:=K) v (shiftedLabel P f b) := by
  classical
  intro j
  let T := Set.range (fun x : {y // y∈fiber f j} => replacedVertex P x)
  have hrep := replacement_family v f P hv j
  change LinearIndepOn K v T ∧ Submodule.span K (v '' T) = familySpan (K:=K) v f j at hrep
  have hm : ∀ x : E, x∈T ↔ ∃ y, f y=some j ∧ replacedVertex P y=x := by
    intro x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,mem_fiber.mp y.property,hy⟩
    · rintro ⟨y,hy,he⟩
      exact ⟨⟨y,mem_fiber.mpr hy⟩,he⟩
  by_cases he : b=j
  · subst j
    have hf : (fiber (shiftedLabel P f b) b : Set E) = insert (P.node P.len) T := by
      ext x
      change x∈fiber (shiftedLabel P f b) b ↔ x∈insert (P.node P.len) T
      rw [mem_fiber, shifted_fiber_iff P f b b (path_start v f P), Set.mem_insert_iff, hm]
      simp [or_comm]
    rw [hf]
    have hnot : P.node P.len∉T := by
      intro ht
      obtain ⟨y,hy,hrep⟩ := (hm _).mp ht
      exact terminal_not_replaced P f (path_start v f P) y (by simp [hy]) hrep
    apply (linearIndepOn_insert hnot).mpr
    exact ⟨hrep.1, by rw [hrep.2]; exact hb⟩
  · have hf : (fiber (shiftedLabel P f b) j : Set E) = T := by
      ext x
      change x∈fiber (shiftedLabel P f b) j ↔ x∈T
      rw [mem_fiber, shifted_fiber_iff P f b j (path_start v f P), hm]
      simp [he]
    rw [hf]
    exact hrep.1

/-- Maximal valid labeling cannot have a reachable augmentation sink:
the valid shift increases the occupied cardinality by exactly one. -/
theorem maximal_no_reachable_sink (hv : valid (K:=K) v f)
    (hmax : ∀ g : E → Option (Fin s), valid (K:=K) v g → occupancy g≤occupancy f)
    (x : E) (hx : Reaches (exchange (K:=K) v f) (source f) x) :
    ¬ sink (K:=K) v f x := by
  intro hs
  obtain ⟨l,p,hsrc,hend,hstep⟩ := hx
  have hp : ∃ l p, Path (exchange (K:=K) v f) (source f) (sink (K:=K) v f) l p := by
    exact ⟨l,p,hsrc,hend.symm ▸ hs,hstep⟩
  obtain ⟨P⟩ := shortest_path hp
  obtain ⟨b,hb⟩ := P.path.2.1
  have hv' := augment_valid v f P hv b hb
  have hc := shifted_occupancy P f b (path_start v f P) (path_successor_assigned v f P)
  have hle := hmax (shiftedLabel P f b) hv'
  change occupancy (shiftedLabel P f b)=occupancy f+1 at hc
  omega

end Augment


/-- A valid labeling of maximum occupied cardinality exists, since
the finite choices include the entirely unassigned labeling. -/
theorem exists_max_valid (s : ℕ) (v : E → V) :
    ∃ f : E → Option (Fin s), valid (K:=K) v f ∧
      ∀ g : E → Option (Fin s), valid (K:=K) v g → occupancy g≤occupancy f := by
  classical
  let good : Finset (E → Option (Fin s)) := Finset.univ.filter (valid (K:=K) v)
  have hn : good.Nonempty := by
    refine ⟨fun _ => none,?_⟩
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    have he : fiber (fun _ : E => (none : Option (Fin s))) j = ∅ := by
      ext x
      simp
    rw [he]
    simp
  obtain ⟨f,hf,hmax⟩ := Finset.exists_max_image good occupancy hn
  exact ⟨f,(Finset.mem_filter.mp hf).2,
    fun g hg => hmax g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩)⟩

theorem fiber_disjoint (f : E → Option (Fin s)) :
    ∀ i j, i≠j → Disjoint (fiber f i) (fiber f j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro x hi hj
  exact hij (Option.some.inj ((mem_fiber.mp hi).symm.trans (mem_fiber.mp hj)))

theorem occupancy_eq_union (f : E → Option (Fin s)) :
    (Finset.univ.biUnion (fiber f)).card=occupancy f := by
  unfold occupancy
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_fiber]
  cases h : f x <;> simp

theorem occupancy_eq_sum (f : E → Option (Fin s)) :
    occupancy f=∑ j, (fiber f j).card := by
  rw [← occupancy_eq_union]
  apply Finset.card_biUnion
  intro i _ j _ hij
  exact fiber_disjoint f i j hij

noncomputable def rankOn (v : E → V) (R : Finset E) : ℕ :=
  Module.finrank K (Submodule.span K (v '' (R : Set E)))

theorem rankOn_mono [FiniteDimensional K V] (v : E → V) {R T : Finset E}
    (h : R⊆T) : rankOn (K:=K) v R≤rankOn (K:=K) v T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

theorem family_rank_eq_card (v : E → V) (f : E → Option (Fin s))
    (hv : valid (K:=K) v f) (j : Fin s) :
    rankOn (K:=K) v (fiber f j)=(fiber f j).card := by
  have h := reachable_inter_card v (fiber f j) (fiber f j) (hv j) (by simp)
  simpa [rankOn] using h

/-- The full finite linear base-packing alternative. Either s disjoint
independent families each span the original vectors, or a deletion
witness costs strictly less than s times its rank drop. -/
theorem linear_base_packing_dichotomy [FiniteDimensional K V] (s : ℕ) (v : E → V) :
    (∃ I : Fin s → Finset E,
      (∀ i j, i≠j → Disjoint (I i) (I j)) ∧
      ∀ j, LinearIndepOn K v (I j : Set E) ∧
        Submodule.span K (v '' (I j : Set E)) =
          Submodule.span K (v '' (Finset.univ : Finset E))) ∨
    (∃ J : Finset E, J.card < s*(rankOn (K:=K) v Finset.univ -
      rankOn (K:=K) v (Finset.univ \ J))) := by
  classical
  obtain ⟨f,hv,hmax⟩ := exists_max_valid (K:=K) s v
  let h := rankOn (K:=K) v Finset.univ
  have hc : ∀ j, (fiber f j).card≤h := by
    intro j
    rw [← family_rank_eq_card v f hv j]
    exact rankOn_mono v (Finset.subset_univ _)
  by_cases hfull : ∀ j, (fiber f j).card=h
  · left
    refine ⟨fiber f, fiber_disjoint f,?_⟩
    intro j
    refine ⟨hv j,?_⟩
    apply Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_mono (Set.image_mono (Finset.subset_univ _)))
    change rankOn (K:=K) v (fiber f j)=h
    rw [family_rank_eq_card v f hv j,hfull j]
  · right
    obtain ⟨j,hj⟩ := not_forall.mp hfull
    have hlt : occupancy f<s*h := by
      rw [occupancy_eq_sum]
      have he : s*h = ∑ _ : Fin s, h := by simp [Nat.nsmul_eq_mul]
      rw [he]
      apply Finset.sum_lt_sum
      · intro i _
        exact hc i
      · exact ⟨j,Finset.mem_univ _,lt_of_le_of_ne (hc j) hj⟩
    let R : Finset E := Finset.univ.filter (fun x =>
      Reaches (exchange (K:=K) v f) (source f) x)
    have hmem : ∀ x, x∈R ↔ Reaches (exchange (K:=K) v f) (source f) x := by
      intro x
      simp [R]
    have hcover : Finset.univ \ R ⊆ Finset.univ.biUnion (fiber f) := by
      intro x hx
      have hnr := (Finset.mem_sdiff.mp hx).2
      cases hfx : f x with
      | none => exact (hnr ((hmem x).mpr (reaches_source hfx))).elim
      | some j =>
        apply Finset.mem_biUnion.mpr
        exact ⟨j,Finset.mem_univ _,mem_fiber.mpr hfx⟩
    have hcoords : ∀ j : Fin s, ∀ x∈R, ∃ c : {y // y∈fiber f j} → K,
        v x=(∑ y, c y • v y) ∧
        ∀ y, c y≠0 → (y : E)∈R := by
      intro j x hx
      have hrx := (hmem x).mp hx
      have hns := maximal_no_reachable_sink v f hv hmax x hrx
      have hs : v x∈familySpan (K:=K) v f j := by
        by_contra hnsj
        exact hns ⟨j,hnsj⟩
      by_cases hxf : x∈fiber f j
      · let y : {z // z∈fiber f j} := ⟨x,hxf⟩
        refine ⟨Pi.single y 1,?_,?_⟩
        · change v x = Fintype.linearCombination K
              (fun z : {z // z∈fiber f j} => v z) (Pi.single y 1)
          rw [Fintype.linearCombination_apply_single, one_smul]
        · intro z hz
          have he : y=z := by
            by_contra hne
            simp [Pi.single_apply, hne, Ne.symm hne] at hz
          subst z
          exact hx
      · refine ⟨coords v f j x hs,(coords_spec v f j x hs).symm,?_⟩
        intro y hy
        exact (hmem y).mpr (reaches_step hrx ⟨j,y.property,hxf,hs,hy⟩)
    let r := rankOn (K:=K) v R
    have hRcard : ∀ j, (R ∩ fiber f j).card=r := by
      intro j
      exact (reachable_inter_card v (fiber f j) R (hv j)
        (reachable_span_eq v (fiber f j) R (hcoords j))).symm
    have hoccup : occupancy f=(Finset.univ \ R).card+s*r := by
      rw [← occupancy_eq_union]
      exact occupied_union_card s r (fiber f) R (fiber_disjoint f) hcover hRcard
    have hrh : r≤h := rankOn_mono v (Finset.subset_univ _)
    have hdef := occupancy_deficit s h r (Finset.univ \ R).card (occupancy f)
      hrh hoccup hlt
    refine ⟨Finset.univ \ R,?_⟩
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ R)]
    exact hdef


/-- The inclusion of any finite subset, as an embedding. -/
def subsetEmbedding (S : Finset E) : {x // x∈S} ↪ E :=
  ⟨Subtype.val,Subtype.val_injective⟩

theorem map_subset_univ (S : Finset E) :
    Finset.univ.map (subsetEmbedding S) = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  · intro hx
    exact Finset.mem_map.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩

theorem map_subset_image (v : E → V) (S : Finset E) (T : Finset {x // x∈S}) :
    v '' (T.map (subsetEmbedding S) : Set E) =
      (fun x : {x // x∈S} => v x) '' (T : Set {x // x∈S}) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact ⟨y,hy,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,Finset.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩

theorem rankOn_map_subset (v : E → V) (S : Finset E) (T : Finset {x // x∈S}) :
    rankOn (K:=K) v (T.map (subsetEmbedding S)) =
      rankOn (K:=K) (fun x : {x // x∈S} => v x) T := by
  exact congrArg (fun D : Set V => Module.finrank K (Submodule.span K D))
    (map_subset_image v S T)

theorem linearIndepOn_map_subset (v : E → V) (S : Finset E)
    (T : Finset {x // x∈S})
    (h : LinearIndepOn K (fun x : {x // x∈S} => v x) (T : Set {x // x∈S})) :
    LinearIndepOn K v (T.map (subsetEmbedding S) : Set E) := by
  let g := fun x : {x : {x // x∈S} // x∈T} => (x : E)
  have hg : Function.Injective g := by intro x y he; exact Subtype.ext (Subtype.ext he)
  have he : Set.range g = (T.map (subsetEmbedding S) : Set E) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact Finset.mem_map.mpr ⟨y,y.property,rfl⟩
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      exact ⟨⟨y,hy⟩,rfl⟩
  rw [← he]
  exact (linearIndepOn_range_iff hg v).mpr h

theorem map_subset_diff (S : Finset E) (T : Finset {x // x∈S}) :
    (Finset.univ \ T).map (subsetEmbedding S) = S \ T.map (subsetEmbedding S) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    refine Finset.mem_sdiff.mpr ⟨y.property,?_⟩
    intro ht
    have ht' := (Finset.mem_map' (subsetEmbedding S)).mp ht
    exact (Finset.mem_sdiff.mp hy).2 ht'
  · intro hx
    obtain ⟨hxS,hxt⟩ := Finset.mem_sdiff.mp hx
    let y : {x // x∈S} := ⟨x,hxS⟩
    exact Finset.mem_map.mpr ⟨y,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hy => hxt (Finset.mem_map.mpr ⟨y,hy,rfl⟩)⟩,rfl⟩

/-- The linear base-packing alternative restricted to any finite
set of vector indices. -/
theorem linear_base_packing_dichotomy_on [FiniteDimensional K V]
    (s : ℕ) (v : E → V) (S : Finset E) :
    (∃ I : Fin s → Finset E,
      (∀ i j, i≠j → Disjoint (I i) (I j)) ∧
      ∀ j, I j⊆S ∧ LinearIndepOn K v (I j : Set E) ∧
        Submodule.span K (v '' (I j : Set E)) =
          Submodule.span K (v '' (S : Set E))) ∨
    (∃ J : Finset E, J⊆S ∧
      J.card < s*(rankOn (K:=K) v S - rankOn (K:=K) v (S \ J))) := by
  classical
  rcases linear_base_packing_dichotomy (K:=K) s (fun x : {x // x∈S} => v x) with
    ⟨I,hd,hi⟩ | ⟨J,hJ⟩
  · left
    refine ⟨fun j => (I j).map (subsetEmbedding S),?_ ,?_⟩
    · intro i j hij
      exact (Finset.disjoint_map (subsetEmbedding S)).mpr (hd i j hij)
    · intro j
      refine ⟨?_, linearIndepOn_map_subset v S (I j) (hi j).1,?_⟩
      · intro x hx
        obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
        exact y.property
      · rw [map_subset_image, (hi j).2, ← map_subset_image v S Finset.univ,
          map_subset_univ]
  · right
    refine ⟨J.map (subsetEmbedding S),?_,?_⟩
    · intro x hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
      exact y.property
    · rw [← rankOn_map_subset v S Finset.univ, map_subset_univ,
        ← rankOn_map_subset v S (Finset.univ \ J), map_subset_diff] at hJ
      simpa only [Finset.card_map] using hJ

/-- The exact compression guarantee: discard at most s times the rank
drop and leave a family supporting s disjoint bases of its own span.
This iterates the strict-deletion alternative, including zero rank
and empty-set cases. -/
theorem linear_base_packing_compression [FiniteDimensional K V]
    (s : ℕ) (v : E → V) (S : Finset E) :
    ∃ R : Finset E, R⊆S ∧ (S \ R).card ≤ s*(rankOn (K:=K) v S-rankOn (K:=K) v R) ∧
      ∃ I : Fin s → Finset E,
        (∀ i j, i≠j → Disjoint (I i) (I j)) ∧
        ∀ j, I j⊆R ∧ LinearIndepOn K v (I j : Set E) ∧
          Submodule.span K (v '' (I j : Set E)) =
            Submodule.span K (v '' (R : Set E)) := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  rcases linear_base_packing_dichotomy_on (K:=K) s v S with ⟨I,hd,hi⟩ | ⟨J,hJsub,hJ⟩
  · refine ⟨S,Finset.Subset.refl _,by simp, I,hd,hi⟩
  · let T := S \ J
    change J.card < s*(rankOn (K:=K) v S - rankOn (K:=K) v T) at hJ
    have ht : T ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
      intro he
      rw [he] at hJ
      simp at hJ
    obtain ⟨R,hRsub,hRbd,I,hd,hi⟩ := ih T ht
    have hRS : R⊆S := hRsub.trans Finset.sdiff_subset
    have hTsub : T⊆S := Finset.sdiff_subset
    have he1 := Finset.card_sdiff_add_card_eq_card hJsub
    have he2 := Finset.card_sdiff_add_card_eq_card hRsub
    have he3 := Finset.card_sdiff_add_card_eq_card hRS
    change T.card+J.card=S.card at he1
    have hcard : (S \ R).card=J.card+(T \ R).card := by omega
    have hmon1 := rankOn_mono (K:=K) v hTsub
    have hmon2 := rankOn_mono (K:=K) v hRsub
    have htel : rankOn (K:=K) v S-rankOn (K:=K) v T+
        (rankOn (K:=K) v T-rankOn (K:=K) v R) =
      rankOn (K:=K) v S-rankOn (K:=K) v R := by omega
    refine ⟨R,hRS,?_,I,hd,hi⟩
    rw [hcard,← htel,Nat.mul_add]
    exact Nat.add_le_add (Nat.le_of_lt hJ) hRbd


/-- Direct six-basis compression form used for an m×r real matrix
in the exact interpolation argument. The original column rank is
at most m, so deleting the complement has cost ≤6(m−h). Each
remaining base has exactly h indices. -/
theorem six_column_base_packing (m r : ℕ) (B : Matrix (Fin m) (Fin r) K) :
    ∃ R : Finset (Fin r), ∃ h : ℕ, h=rankOn (K:=K) B.col R ∧
      h≤m ∧ (Finset.univ \ R).card≤6*(m-h) ∧
      ∃ I : Fin 6 → Finset (Fin r),
        (∀ i j, i≠j → Disjoint (I i) (I j)) ∧
        ∀ j, I j⊆R ∧ (I j).card=h ∧ LinearIndepOn K B.col (I j : Set (Fin r)) ∧
          Submodule.span K (B.col '' (I j : Set (Fin r))) =
            Submodule.span K (B.col '' (R : Set (Fin r))) := by
  obtain ⟨R,hR,hbudget,I,hd,hi⟩ := linear_base_packing_compression
    (K:=K) 6 B.col Finset.univ
  let h := rankOn (K:=K) B.col R
  have hfull : rankOn (K:=K) B.col Finset.univ≤m := by
    have hm : Module.finrank K (Submodule.span K
        (B.col '' (Finset.univ : Finset (Fin r)))) ≤
        Module.finrank K (⊤ : Submodule K (Fin m → K)) :=
      Submodule.finrank_mono le_top
    simpa [rankOn] using hm
  have hh : h≤rankOn (K:=K) B.col Finset.univ := rankOn_mono B.col hR
  refine ⟨R,h,rfl,hh.trans hfull, ?_, I,hd,?_⟩
  · exact hbudget.trans (Nat.mul_le_mul_left 6 (by omega))
  · intro j
    obtain ⟨hsub,hind,hspan⟩ := hi j
    refine ⟨hsub, ?_, hind,hspan⟩
    have he : rankOn (K:=K) B.col (I j)=(I j).card := by
      simpa [rankOn] using reachable_inter_card B.col (I j) (I j) hind (by simp)
    unfold rankOn at he
    rw [hspan] at he
    exact he.symm

#print axioms replacement_det_ne_zero
#print axioms replacement_family
#print axioms augment_valid
#print axioms maximal_no_reachable_sink
#print axioms path_exchange_coords
#print axioms exists_max_valid
#print axioms linear_base_packing_dichotomy
#print axioms linear_base_packing_dichotomy_on
#print axioms linear_base_packing_compression
#print axioms six_column_base_packing

end Vu.StubbornBasePacking
