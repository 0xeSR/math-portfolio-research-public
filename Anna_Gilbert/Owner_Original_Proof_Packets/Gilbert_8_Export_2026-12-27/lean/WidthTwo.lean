import GraphDecision
/-! Width two in the vertex elimination formulation. In reverse order
a vertex may have zero or one old neighbour, or two joined by a fill edge.
Build a full binary expression, retaining missing edges as free leaves. -/
namespace Gilbert.WidthTwo
open Finset

variable {V : Type*} [DecidableEq V]

inductive Elim : Finset V → Finset (Sym2 V) → Prop where
  | base {u v : V} {A} (ne : u ≠ v) (sub : A ⊆ {s(u,v)}) : Elim {u,v} A
  | step {S A B} {z : V} {N : Finset V} (prior : Elim S A)
      (fresh : z ∉ S) (sub : N ⊆ S) (small : N.card ≤ 2)
      (fill : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → s(a,b) ∈ A)
      (edges : ∀ e ∈ B, e ∈ A ∨ ∃ x ∈ N, e = s(x,z)) :
      Elim (insert z S) B

inductive Net : Finset V → Finset (Sym2 V) → V → V → ℕ → Prop where
  | tip {u v : V} (ne : u ≠ v) : Net {u,v} {s(u,v)} u v 1
  | par {S T A B u v n m} (l : Net S A u v n) (r : Net T B u v m)
      (meet : S ∩ T = {u,v}) (dis : Disjoint A B) :
      Net (S ∪ T) (A ∪ B) u v (n+m)
  | ser {S T A B u v x n m} (l : Net S A u x n) (r : Net T B x v m)
      (meet : S ∩ T = {x}) (ne : u ≠ v) (dis : Disjoint A B) :
      Net (S ∪ T) (A ∪ B) u v (n+m)

variable {S T : Finset V} {A B : Finset (Sym2 V)} {u v : V} {n : ℕ}

lemma ends (h : Net S A u v n) : u ∈ S ∧ v ∈ S ∧ u ≠ v := by
  induction h with
  | tip ne => simp [ne]
  | par _ _ _ _ a _ => exact ⟨mem_union_left _ a.1,mem_union_left _ a.2.1,a.2.2⟩
  | ser _ _ _ ne _ a b => exact ⟨mem_union_left _ a.1,mem_union_right _ b.2.1,ne⟩

lemma inside (h : Net S A u v n) {a b : V} (e : s(a,b) ∈ A) : a ∈ S ∧ b ∈ S ∧ a ≠ b := by
  induction h with
  | tip ne =>
    simp only [mem_singleton,Sym2.eq_iff] at e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ne,Ne.symm ne]
  | par _ _ _ _ l r | ser _ _ _ _ _ l r =>
    rcases mem_union.mp e with t|t
    · exact ⟨mem_union_left _ (l t).1,mem_union_left _ (l t).2.1,(l t).2.2⟩
    · exact ⟨mem_union_right _ (r t).1,mem_union_right _ (r t).2.1,(r t).2.2⟩

lemma incident (h : Net S A u v n) {a : V} (ha : a ∈ S) : ∃ b, s(a,b) ∈ A := by
  induction h with
  | @tip x y ne =>
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨y,mem_singleton_self _⟩
    · exact ⟨x,mem_singleton.mpr (Sym2.eq_swap)⟩
  | par _ _ _ _ l r | ser _ _ _ _ _ l r =>
    rcases mem_union.mp ha with t|t
    · obtain ⟨b,k⟩ := l t; exact ⟨b,mem_union_left _ k⟩
    · obtain ⟨b,k⟩ := r t; exact ⟨b,mem_union_right _ k⟩

def add (A : Finset (Sym2 V)) (a b z : V) := insert s(a,z) (insert s(b,z) A)

lemma fresh_dis (t : Net T B u v n) (d : Disjoint A B) {a b z : V} (f : z ∉ T) :
    Disjoint (add A a b z) B := by
  rw [add,disjoint_insert_left,disjoint_insert_left]
  exact ⟨fun e => f (inside t e).2.1,fun e => f (inside t e).2.1,d⟩

lemma sprout (a b z : V) (ne : a ≠ b) (az : a ≠ z) (bz : b ≠ z) :
    Net (insert z {a,b}) (add {s(a,b)} a b z) a b (1+2) := by
  have k := Net.ser (Net.tip az) (Net.tip bz.symm)
    (by ext; simp; grind) ne (by simp; grind)
  have p := Net.par (Net.tip ne) k (by ext; simp; grind) (by simp; grind)
  convert p using 1
  · ext; simp
  · ext; simp [add,Sym2.eq_swap (a:=z) (b:=b)]; grind

lemma expand (h : Net S A u v n) {a b z : V} (e : s(a,b) ∈ A) (f : z ∉ S) :
    Net (insert z S) (add A a b z) u v (n+2) := by
  induction h with
  | @tip x y ne =>
    have az : x ≠ z := by rintro rfl; simp at f
    have bz : y ≠ z := by rintro rfl; simp at f
    simp only [mem_singleton,Sym2.eq_iff] at e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact sprout _ _ _ ne az bz
    · rw [add,insert_comm s(a,z) s(b,z)]; exact sprout _ _ _ ne az bz
  | @par S T A B u v n m l r meet dis il ir =>
    simp only [mem_union,not_or] at f
    rcases mem_union.mp e with t|t
    · have w := Net.par (il t f.1) r (by rw [insert_inter_of_notMem f.2,meet])
        (fresh_dis r dis f.2)
      simpa only [insert_union,add,Nat.add_right_comm n 2 m] using w
    · have w := Net.par l (ir t f.2) (by rw [inter_comm,insert_inter_of_notMem f.1,inter_comm,meet])
        (fresh_dis l dis.symm f.1).symm
      simpa only [union_insert,add,Nat.add_assoc] using w
  | @ser S T A B u v x n m l r meet ne dis il ir =>
    simp only [mem_union,not_or] at f
    rcases mem_union.mp e with t|t
    · have w := Net.ser (il t f.1) r (by rw [insert_inter_of_notMem f.2,meet]) ne
        (fresh_dis r dis f.2)
      simpa only [insert_union,add,Nat.add_right_comm n 2 m] using w
    · have w := Net.ser l (ir t f.2) (by rw [inter_comm,insert_inter_of_notMem f.1,inter_comm,meet]) ne
        (fresh_dis l dis.symm f.1).symm
      simpa only [union_insert,add,Nat.add_assoc] using w

lemma find_pair (h : Net S A u v n) {N : Finset V} (sub : N ⊆ S) (small : N.card ≤ 2)
    (fill : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → s(a,b) ∈ A) :
    ∃ a b, s(a,b) ∈ A ∧ N ⊆ {a,b} := by
  by_cases two : N.card = 2
  · obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
    exact ⟨a,b,fill a (by simp) b (by simp) ne,Subset.rfl⟩
  by_cases one : N.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp one
    obtain ⟨b,t⟩ := incident h (sub (mem_singleton_self a))
    exact ⟨a,b,t,by simp⟩
  have z : N = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨b,t⟩ := incident h (ends h).1
  exact ⟨u,b,t,by simp [z]⟩

theorem completion (h : Elim S A) :
    ∃ B u v n, Net S B u v n ∧ A ⊆ B ∧ n+3 = 2*S.card := by
  induction h with
  | base ne sub => exact ⟨_,_,_,_,Net.tip ne,sub,by simp [ne]⟩
  | @step S A C z N _ fresh sub small fill edges ih =>
    obtain ⟨B,u,v,n,t,inc,size⟩ := ih
    obtain ⟨a,b,e,cov⟩ := find_pair t sub small (fun a ha b hb ne => inc (fill a ha b hb ne))
    refine ⟨_,_,_,_,expand t e fresh,?_,by rw [card_insert_of_notMem fresh]; omega⟩
    intro k hk
    rcases edges k hk with l|⟨x,hx,rfl⟩
    · exact mem_insert_of_mem (mem_insert_of_mem (inc l))
    have := cov hx
    simp only [mem_insert,mem_singleton] at this
    rcases this with rfl|rfl <;> simp [add]

end Gilbert.WidthTwo
#print axioms Gilbert.WidthTwo.completion
