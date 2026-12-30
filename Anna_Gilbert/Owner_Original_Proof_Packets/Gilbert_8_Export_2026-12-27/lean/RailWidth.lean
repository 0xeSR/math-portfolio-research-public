import RailBags

/-! Width certificates. The tree has one spine from 0 to 4n+4 and
a leaf attached for each (item, side). The path uses the same index set
as the spine. -/
namespace Gilbert.RailWidth
open Finset Gilbert.RailGraph Gilbert.RailGraph.V Gilbert.RailBags
variable {n : ℕ}

def PathCertificate (G : SimpleGraph (V n)) (B : ℕ → Finset (V n)) : Prop :=
  (∀ j, (B j).card ≤ 5) ∧
  (∀ u, ∃ j ≤ 4*n+4, u ∈ B j) ∧
  (∀ a b, G.Adj a b → ∃ j ≤ 4*n+4, a ∈ B j ∧ b ∈ B j) ∧
  (∀ i j k, i ≤ j → j ≤ k → ∀ u, u ∈ B i → u ∈ B k → u ∈ B j)

def TreeCertificate (G : SimpleGraph (V n)) (B : ℕ → Finset (V n))
    (P : Idx n → Bool → Finset (V n)) (parent : Idx n → Bool → ℕ) : Prop :=
  (∀ j, (B j).card ≤ 4) ∧
  (∀ i b, (P i b).card ≤ 4 ∧ parent i b ≤ 4*n+4) ∧
  (∀ u, (∃ j ≤ 4*n+4, u ∈ B j) ∨ ∃ i b, u ∈ P i b) ∧
  (∀ a b, G.Adj a b → (∃ j ≤ 4*n+4, a ∈ B j ∧ b ∈ B j) ∨
    ∃ i c, a ∈ P i c ∧ b ∈ P i c) ∧
  (∀ i j k, i ≤ j → j ≤ k → ∀ u, u ∈ B i → u ∈ B k → u ∈ B j) ∧
  (∀ i b u, u ∈ P i b → u ∉ B (parent i b) →
    (∀ j, u ∉ B j) ∧ ∀ k c, u ∈ P k c → k = i ∧ c = b)

def parent (i : Idx n) (b : Bool) := label (mid i b)

lemma pendant (i : Idx n) (b : Bool) : parent i b ≤ 4*n+4 ∧
    pre i b ∈ spine n (parent i b) ∧ post i b ∈ spine n (parent i b) ∧
    mid i b ∈ extra n (parent i b) := by
  have h := i.isLt
  cases b <;> simp [parent,label,spine,run,core,extra,middle] <;> omega

lemma cover {u v : V n} (e : Arc u v) :
    (∃ j ≤ 4*n+4, u ∈ spine n j ∧ v ∈ spine n j) ∨
    ∃ i c, u ∈ leaf i c ∧ v ∈ leaf i c := by
  cases e with
  | long => left; exact ⟨0,by omega,by simp [spine,run,core,label],by simp [spine]⟩
  | entry b => left; exact ⟨0,by omega,by simp [spine,run,core,label],by cases b <;> simp [spine,run,core,label]⟩
  | exit b =>
    left; exact ⟨4*n+2,by omega,by cases b <;> simp [spine,run,core,label],by simp [spine]⟩
  | first i =>
    left
    exact ⟨4*i.val,by omega,by simp [spine,run,core,label],by simp [spine,run,core,label]⟩
  | second i =>
    left
    exact ⟨4*i.val+2,by omega,by simp [spine,run,core,label],by simp [spine,run,core,label]⟩
  | short i b | left i b | right i b => right; exact ⟨i,b,by simp [leaf],by simp [leaf]⟩
  | gap i j b h =>
    left
    cases b
    · exact ⟨4*i.val+4,by omega,by simp [spine,run,core,label],by simp [spine,run,core,label]; omega⟩
    · exact ⟨4*i.val+3,by omega,by simp [spine,run,core,label],by simp [spine,run,core,label]; omega⟩

theorem tree (n : ℕ) : TreeCertificate (graph n) (spine n) leaf parent := by
  refine ⟨spine_size n,fun i b => ⟨?_,(pendant i b).1⟩,?_,?_,
    fun _ _ _ a b _ => backbone a b,?_⟩
  · unfold leaf
    exact (card_insert_le _ _).trans (by
      have h := card_insert_le (mid i b) ({post i b} : Finset (V n))
      rw [card_singleton] at h
      omega)
  · intro u
    cases u with
    | s | t => left; exact ⟨0,by omega,by simp [spine,run,core,label]⟩
    | pre i b | post i b | mid i b => right; exact ⟨i,b,by simp [leaf]⟩
  · intro a b e
    rcases e with e|e
    · exact cover e
    rcases cover e with ⟨j,m,u,v⟩|⟨i,c,u,v⟩
    · exact Or.inl ⟨j,m,v,u⟩
    · exact Or.inr ⟨i,c,v,u⟩
  · intro i b u m h
    simp only [leaf,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact (h (pendant i b).2.1).elim
    · simp [spine,run,core,leaf]
    · exact (h (pendant i b).2.2.1).elim

lemma sub (i : Idx n) (b : Bool) : leaf i b ⊆ path n (parent i b) := by
  obtain ⟨_,a,c,d⟩ := pendant i b
  intro u m
  simp only [leaf,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact mem_union_left _ a
  · exact mem_union_right _ d
  · exact mem_union_left _ c

theorem chain (n : ℕ) : PathCertificate (graph n) (path n) := by
  obtain ⟨_,_,vertices,edges,_⟩ := tree n
  refine ⟨path_size n,?_,?_,fun _ _ _ a b _ => interval a b⟩
  · intro u
    rcases vertices u with ⟨j,m,z⟩|⟨i,b,z⟩
    · exact ⟨j,m,mem_union_left _ z⟩
    · exact ⟨_,(pendant i b).1,sub i b z⟩
  · intro u v e
    rcases edges u v e with ⟨j,m,z,w⟩|⟨i,b,z,w⟩
    · exact ⟨j,m,mem_union_left _ z,mem_union_left _ w⟩
    · exact ⟨_,(pendant i b).1,sub i b z,sub i b w⟩

end Gilbert.RailWidth
#print axioms Gilbert.RailWidth.tree
#print axioms Gilbert.RailWidth.chain
