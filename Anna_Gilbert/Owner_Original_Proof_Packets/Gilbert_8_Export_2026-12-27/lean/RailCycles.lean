import Boundary
/-! Q2. The complete hitting argument after classifying broken cycles into
local forcing and global rail cycles. The private sets can include or omit
heavy edges. No restriction is imposed on the candidate support. -/
namespace Gilbert.RailCycles
open Finset Gilbert.Boundary

variable {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
abbrev Copy (I : Type*) [Fintype I] := Fin (Fintype.card I + 1)

structure System (I E : Type*) [Fintype I] where
  short : I × Bool ↪ E
  force : I → Copy I → Copy I → Finset E
  globalSet : Bool → Finset I → Copy I → Finset E
  disj : ∀ i j k, j ≠ k → Disjoint (force i j j) (force i k k)
  spec : ∀ i b r D j, short (i,b) ∈ globalSet r D j ↔ b = r ∧ i ∉ D

variable (R : System I E) (w : I → ℕ) (T : ℕ)

def Hits (S : Finset E) : Prop :=
  (∀ i j k, R.short (i,true) ∈ S ∨ R.short (i,false) ∈ S ∨
    ∃ e ∈ S, e ∈ R.force i j k) ∧
  (∀ b D j, (∑ i ∈ D, w i) < T → ∃ e ∈ S, e ∈ R.globalSet b D j)

omit [DecidableEq I] in
theorem forced (S : Finset E) (h : Hits R w T S) (size : S.card ≤ Fintype.card I) :
    ∃ f : I → Bool, S = univ.image (fun i => R.short (i,f i)) := by
  have each : ∀ i, ∃ b, R.short (i,b) ∈ S := by
    intro i
    by_contra! miss
    have ex : ∀ j, ∃ e ∈ S, e ∈ R.force i j j :=
      fun j => ((h.1 i j j).resolve_left (miss true)).resolve_left (miss false)
    choose e a b using ex
    have inj : Function.Injective e := by
      intro j k eq
      by_contra ne
      exact disjoint_left.mp (R.disj i j k ne) (b j) (eq.symm ▸ b k)
    have le := card_le_card (show univ.image e ⊆ S from image_subset_iff.mpr (fun j _ => a j))
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at le
    omega
  choose f hf using each
  refine ⟨f,Eq.symm (eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => hf i)) ?_)⟩
  rw [card_image_of_injective _ (by
    intro i j e
    exact congrArg Prod.fst (R.short.injective e)),card_univ]
  exact size

lemma rail_test (f : I → Bool) (b : Bool) :
    (∀ D j, (∑ i ∈ D, w i) < T →
      ∃ e ∈ univ.image (fun i => R.short (i,f i)), e ∈ R.globalSet b D j) ↔
      T ≤ ∑ i ∈ univ.filter (fun i => f i = b), w i := by
  constructor
  · intro h
    by_contra! l
    obtain ⟨e,he,a⟩ := h _ ⟨0,by omega⟩ l
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨p,q⟩ := (R.spec _ _ _ _ _).mp a
    exact q (mem_filter.mpr ⟨mem_univ _,p⟩)
  · intro ge D j l
    by_contra! miss
    have sub : univ.filter (fun i => f i = b) ⊆ D := by
      intro i hi
      by_contra absent
      exact miss _ (mem_image_of_mem _ (mem_univ i))
        ((R.spec _ _ _ _ _).mpr ⟨(mem_filter.mp hi).2,absent⟩)
    exact l.not_ge (ge.trans (sum_le_sum_of_subset sub))

theorem partition_iff (total : ∑ i, w i = 2*T) :
    (∃ S, S.card ≤ Fintype.card I ∧ Hits R w T S) ↔ ∃ A : Finset I, ∑ i ∈ A, w i = T := by
  constructor
  · rintro ⟨S,sz,h⟩
    obtain ⟨f,rfl⟩ := forced R w T S h sz
    let A := univ.filter (fun i => f i = true)
    have l := (rail_test R w T f true).mp (h.2 true)
    have r := (rail_test R w T f false).mp (h.2 false)
    have eq : univ.filter (fun i => f i = false) = Aᶜ := by ext i; simp [A]
    rw [eq] at r
    change T ≤ ∑ i ∈ A, w i at l
    exact ⟨A,(rails A w T 0 total).mp (by omega)⟩
  · rintro ⟨A,ha⟩
    let f := fun i => decide (i ∈ A)
    refine ⟨univ.image (fun i => R.short (i,f i)),card_image_le.trans (by simp),?_,?_⟩
    · intro i j k
      have m := mem_image_of_mem (fun i => R.short (i,f i)) (mem_univ i)
      dsimp only at m
      cases e : f i
      · exact .inr (.inl (by rwa [e] at m))
      · exact .inl (by rwa [e] at m)
    · intro b
      apply (rail_test R w T f b).mpr
      have t := sum_add_sum_compl A w
      cases b
      · have eq : univ.filter (fun i => f i = false) = Aᶜ := by ext i; simp [f]
        rw [eq]; omega
      · have eq : univ.filter (fun i => f i = true) = A := by ext i; simp [f]
        rw [eq,ha]

end Gilbert.RailCycles
#print axioms Gilbert.RailCycles.partition_iff
