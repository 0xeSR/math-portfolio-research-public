import WidthProgram
/-! A first-order data structure recording the binary decomposition.
The endpoints at each leaf give its key in the original graph. -/
namespace Gilbert.TaggedNet
open Gilbert.WidthTwo Finset

inductive Tree (V : Type*) where
  | tip (a b : V)
  | par (p q : Tree V)
  | ser (p q : Tree V)
  deriving Repr

variable {V : Type*} [DecidableEq V]

def keys : Tree V → Finset (Sym2 V)
  | .tip a b => {s(a,b)}
  | .par p q | .ser p q => keys p ∪ keys q

def leaves : Tree V → ℕ
  | .tip _ _ => 1
  | .par p q | .ser p q => leaves p + leaves q

inductive Valid : Tree V → Finset V → V → V → Prop where
  | tip {u v : V} (ne : u ≠ v) : Valid (.tip u v) {u,v} u v
  | par {p q S T u v} (l : Valid p S u v) (r : Valid q T u v)
      (meet : S ∩ T = {u,v}) (dis : Disjoint (keys p) (keys q)) :
      Valid (.par p q) (S ∪ T) u v
  | ser {p q S T u v x} (l : Valid p S u x) (r : Valid q T x v)
      (meet : S ∩ T = {x}) (ne : u ≠ v) (dis : Disjoint (keys p) (keys q)) :
      Valid (.ser p q) (S ∪ T) u v

variable {p q : Tree V} {S T : Finset V} {u v a b z : V}

lemma project (t : Valid p S u v) : Net S (keys p) u v (leaves p) := by
  induction t with
  | tip ne => exact .tip ne
  | par _ _ meet dis l r => exact .par l r meet dis
  | ser _ _ meet ne dis l r => exact .ser l r meet ne dis

def grow (e : Sym2 V) (z : V) : Tree V → Tree V
  | .tip x y => if s(x,y) = e then
      .par (.tip x y) (.ser (.tip x z) (.tip z y)) else .tip x y
  | .par l r => .par (grow e z l) (grow e z r)
  | .ser l r => .ser (grow e z l) (grow e z r)

lemma unchanged {e : Sym2 V} (h : e ∉ keys p) (z : V) : grow e z p = p := by
  induction p with
  | tip x y => simp only [keys,mem_singleton] at h; simp [grow,Ne.symm h]
  | par l r i j | ser l r i j =>
    simp only [keys,mem_union,not_or] at h
    simp [grow,i h.1,j h.2]

lemma grown (t : Valid p S u v) (e : s(a,b) ∈ keys p) (fresh : z ∉ S) :
    let g := grow s(a,b) z p
    Valid g (insert z S) u v ∧ keys g = add (keys p) a b z ∧ leaves g = leaves p + 2 := by
  induction t with
  | @tip x y ne =>
    simp only [keys,mem_singleton] at e
    have xz : x ≠ z := by rintro rfl; simp at fresh
    have yz : y ≠ z := by rintro rfl; simp at fresh
    have k := Valid.ser (Valid.tip xz) (Valid.tip yz.symm)
      (by ext; simp; grind) ne (by simp [keys]; grind)
    have g := Valid.par (Valid.tip ne) k (by ext; simp; grind) (by simp [keys]; grind)
    dsimp only
    rw [grow,if_pos e.symm]
    refine ⟨?_,?_,rfl⟩
    · convert g using 1; ext; simp
    · rw [Sym2.eq_iff] at e
      have swap : s(z,y) = s(y,z) := Sym2.eq_swap
      ext i; simp only [keys,add,mem_insert,mem_union,mem_singleton,swap]; grind
  | @par p q S T u v l r meet dis il ir =>
    dsimp only
    rw [grow]
    simp only [mem_union,not_or] at fresh
    rcases mem_union.mp e with m|m
    · obtain ⟨k,w,n⟩ := il m fresh.1
      rw [unchanged (disjoint_left.mp dis m)]
      have d : Disjoint (keys (grow s(a,b) z p)) (keys q) := w.symm ▸ fresh_dis (project r) dis fresh.2
      have y := Valid.par k r (by rw [insert_inter_of_notMem fresh.2,meet]) d
      refine ⟨by simpa only [insert_union] using y,?_,?_⟩
      · simp only [keys,w,add,insert_union]
      · simp only [leaves,n]; omega
    · obtain ⟨k,w,n⟩ := ir m fresh.2
      rw [unchanged (disjoint_left.mp dis.symm m)]
      have d : Disjoint (keys p) (keys (grow s(a,b) z q)) := by
        rw [w]; exact (fresh_dis (project l) dis.symm fresh.1).symm
      have y := Valid.par l k (by rw [inter_comm,insert_inter_of_notMem fresh.1,inter_comm,meet]) d
      refine ⟨by simpa only [union_insert] using y,?_,?_⟩
      · simp only [keys,w,add,union_insert]
      · simp only [leaves,n]; omega
  | @ser p q S T u v x l r meet ne dis il ir =>
    dsimp only
    rw [grow]
    simp only [mem_union,not_or] at fresh
    rcases mem_union.mp e with m|m
    · obtain ⟨k,w,n⟩ := il m fresh.1
      rw [unchanged (disjoint_left.mp dis m)]
      have d : Disjoint (keys (grow s(a,b) z p)) (keys q) := w.symm ▸ fresh_dis (project r) dis fresh.2
      have y := Valid.ser k r (by rw [insert_inter_of_notMem fresh.2,meet]) ne d
      refine ⟨by simpa only [insert_union] using y,?_,?_⟩
      · simp only [keys,w,add,insert_union]
      · simp only [leaves,n]; omega
    · obtain ⟨k,w,n⟩ := ir m fresh.2
      rw [unchanged (disjoint_left.mp dis.symm m)]
      have d : Disjoint (keys p) (keys (grow s(a,b) z q)) := by
        rw [w]; exact (fresh_dis (project l) dis.symm fresh.1).symm
      have y := Valid.ser l k (by rw [inter_comm,insert_inter_of_notMem fresh.1,inter_comm,meet]) ne d
      refine ⟨by simpa only [union_insert] using y,?_,?_⟩
      · simp only [keys,w,add,union_insert]
      · simp only [leaves,n]; omega

end Gilbert.TaggedNet
#print axioms Gilbert.TaggedNet.grown
