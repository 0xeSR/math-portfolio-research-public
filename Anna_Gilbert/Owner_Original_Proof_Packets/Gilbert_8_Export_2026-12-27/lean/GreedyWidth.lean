import BagMinor
import TaggedNet

/-! Greedy compilation from a finite graph. No decomposition is supplied.
Graphs with fewer than two vertices are handled by the decision wrapper. -/
namespace Gilbert.GreedyWidth
open Gilbert.BagMinor Gilbert.BagOrder Gilbert.WidthTwo Gilbert.TaggedNet Finset
variable {V : Type*} [LinearOrder V]

def first (S : Finset V) : Option V :=
  if h : S.Nonempty then some (S.min' h) else none

lemma found {S : Finset V} (ne : S.Nonempty) : ∃ x ∈ S, first S = some x :=
  ⟨_,min'_mem S ne,by simp [first,ne]⟩

def pick (S : Finset V) (P : V → V → Prop) [∀ a b, Decidable (P a b)] : Option (V × V) := do
  let a ← first (S.filter fun a => ∃ b ∈ S, P a b)
  let b ← first (S.filter (P a))
  pure (a,b)

lemma picked {S : Finset V} {P : V → V → Prop} [∀ a b, Decidable (P a b)]
    (ex : ∃ a ∈ S, ∃ b ∈ S, P a b) :
    ∃ a ∈ S, ∃ b ∈ S, P a b ∧ pick S P = some (a,b) := by
  obtain ⟨a,h,k⟩ := ex
  obtain ⟨u,m,r⟩ := found (show (S.filter fun x => ∃ y ∈ S, P x y).Nonempty from
    ⟨a,mem_filter.mpr ⟨h,k⟩⟩)
  obtain ⟨i,b,j,p⟩ := mem_filter.mp m
  obtain ⟨v,l,t⟩ := found (show (S.filter (P u)).Nonempty from ⟨b,mem_filter.mpr ⟨j,p⟩⟩)
  obtain ⟨w,f⟩ := mem_filter.mp l
  exact ⟨u,i,v,w,f,by simp [pick,r,t]⟩

def compile : ℕ → Finset V → Finset (Sym2 V) → Option (TaggedNet.Tree V)
  | 0, S, _ => (pick S (fun a b => a ≠ b)).map (fun p => .tip p.1 p.2)
  | n+1, S, A => do
    let z ← first (S.filter fun z => (nbr S A z).card ≤ 2)
    let p ← compile n (S.erase z) (suppress S A z)
    let K := keys p
    let N := nbr S A z
    let e ← pick (S.erase z) (fun a b => s(a,b) ∈ K ∧ N ⊆ {a,b})
    pure (grow s(e.1,e.2) z p)

theorem compiled (n : ℕ) (S : Finset V) (A : Finset (Sym2 V)) (w : Width S A)
    (size : S.card = n+2) :
    ∃ p u v, compile n S A = some p ∧ Valid p S u v ∧ A ⊆ keys p ∧ leaves p = 2*n+1 := by
  induction n generalizing S A with
  | zero =>
    obtain ⟨x,y,d,h⟩ := card_eq_two.mp size
    obtain ⟨a,i,b,j,k,e⟩ := picked (S:=S) (P:=fun a b => a ≠ b)
      ⟨x,by simp [h],y,by simp [h],d⟩
    have t : ({a,b} : Finset V) = S := eq_of_subset_of_card_le
      (insert_subset i (singleton_subset_iff.mpr j)) (by simp [size,k])
    refine ⟨.tip a b,a,b,by simp [compile,e],by rw [← t]; exact .tip k,?_,rfl⟩
    intro z m
    induction z using Sym2.ind with
    | _ u v =>
      obtain ⟨l,r,ne⟩ := support w m
      rw [← t] at l r
      simp only [mem_insert,mem_singleton] at l r
      simp only [keys,mem_singleton,Sym2.eq_iff]; grind
  | succ n ih =>
    obtain ⟨z,m,l⟩ := low_vertex w (by omega)
    obtain ⟨x,hx,h⟩ := found (show (S.filter fun x => (nbr S A x).card ≤ 2).Nonempty from
      ⟨z,mem_filter.mpr ⟨m,l⟩⟩)
    obtain ⟨i,j⟩ := mem_filter.mp hx
    obtain ⟨p,u,v,c,t,sub,length⟩ := ih (S.erase x) (suppress S A x)
      (survives w x j) (by rw [card_erase_of_mem i]; omega)
    obtain ⟨a,b,r,q⟩ := find_pair (project t) (filter_subset _ _) j
      (fun a m b k d => sub (mem_union_right _ (pair_mem.mpr ⟨m,k,d⟩)))
    obtain ⟨aa,bb,_⟩ := inside (project t) r
    obtain ⟨s1,_,s2,_,⟨g,d⟩,out⟩ := picked (S:=S.erase x)
      (P:=fun a b => s(a,b) ∈ keys p ∧ nbr S A x ⊆ {a,b}) ⟨a,aa,b,bb,r,q⟩
    obtain ⟨valid,items,count⟩ := grown t g (z:=x) (notMem_erase _ _)
    rw [insert_erase i] at valid
    refine ⟨_,u,v,?_,valid,?_,by omega⟩
    · simp [compile,h,c,out]
    · rw [items]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨ha,hb,ne⟩ := support w he
        by_cases p1 : a = x
        · subst a
          have k := d (mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,hb⟩,by rwa [Sym2.eq_swap]⟩)
          rw [Sym2.eq_swap]
          simp only [mem_insert,mem_singleton] at k
          rcases k with rfl|rfl <;> simp [add]
        by_cases p2 : b = x
        · subst b
          have k := d (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,ha⟩,he⟩)
          simp only [mem_insert,mem_singleton] at k
          rcases k with rfl|rfl <;> simp [add]
        exact mem_insert_of_mem (mem_insert_of_mem (sub (mem_union_left _ (mem_inter.mpr
          ⟨he,pair_mem.mpr ⟨mem_erase.mpr ⟨p1,ha⟩,mem_erase.mpr ⟨p2,hb⟩,ne⟩⟩))))

end Gilbert.GreedyWidth
#print axioms Gilbert.GreedyWidth.compiled
