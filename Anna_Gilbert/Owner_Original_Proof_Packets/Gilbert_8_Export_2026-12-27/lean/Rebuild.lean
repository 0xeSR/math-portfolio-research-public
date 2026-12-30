import BacktrackPair
/-! Witness reconstruction. The selected child distances stay integral.
At original edges distances are rounded up to one. -/
namespace Gilbert.Rebuild
open Gilbert.BacktrackPair Gilbert.IntegerDP Gilbert.IntegerBands Gilbert.TaggedNet
open Gilbert.IntervalProgram Gilbert.MergeIntervals Gilbert.IntervalCharge Gilbert.IntervalExistence
open Gilbert.EndpointSize Finset
variable {V : Type*} [DecidableEq V]

def node (s : Bool) (p q : TaggedNet.Tree V) := if s then TaggedNet.Tree.ser p q else .par p q

def select (s : Bool) (p q : Table) (c : ℕ) (z : ℤ) : ℕ × ℤ × ℤ :=
  match choose s p q c z with
  | none => (0,z,z)
  | some k => (k.budget,if s then firstLen k.a k.b z else z,
                         if s then secondLen k.a k.b z else z)

def mix (p : TaggedNet.Tree V) (a b : Sym2 V → ℕ) : Sym2 V → ℕ :=
  let E := keys p
  fun e => if e ∈ E then a e else b e

def floorLen (z : ℤ) := max 1 z.toNat
def rebuild (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (io : Bool) (M : ℕ) :
    TaggedNet.Tree V → ℕ → ℤ → Sym2 V → ℕ
  | .tip _ _, _, z => fun _ => floorLen z
  | .par p q, c, z =>
    let k := select false (tab D w io M p) (tab D w io M q) c z
    mix p (rebuild D w io M p k.1 k.2.1) (rebuild D w io M q (c-k.1) k.2.2)
  | .ser p q, c, z =>
    let k := select true (tab D w io M p) (tab D w io M q) c z
    mix p (rebuild D w io M p k.1 k.2.1) (rebuild D w io M q (c-k.1) k.2.2)

variable {D : Finset (Sym2 V)} {w r : Sym2 V → ℕ} {io : Bool} {M c : ℕ}
    {p q : TaggedNet.Tree V} {z : ℤ}

lemma same (t : TaggedNet.Tree V) (h : ∀ e ∈ keys t, w e = r e) :
    view D w t = view D r t := by
  induction t with
  | tip x y =>
    simp only [view]
    have e := h s(x,y) (by simp [keys])
    split <;> simp [e]
  | par _ _ a b | ser _ _ a b =>
    rw [view,view,a (fun e l => h _ (mem_union_left _ l)),b (fun e l => h _ (mem_union_right _ l))]

lemma lifted (x y t : ℤ) (h : Tri x y t) : Tri (floorLen x) (floorLen y) (floorLen t) := by
  have a : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ t ∧ x ≤ y+t ∧ y ≤ x+t ∧ t ≤ x+y := by
    unfold Tri at h
    exact_mod_cast h
  have b : 0 ≤ floorLen x ∧ 0 ≤ floorLen y ∧ 0 ≤ floorLen t ∧
      floorLen x ≤ floorLen y + floorLen t ∧ floorLen y ≤ floorLen x + floorLen t ∧
      floorLen t ≤ floorLen x + floorLen y := by unfold floorLen; omega
  unfold Tri; exact_mod_cast b

def Edited (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (io : Bool)
    (t : TaggedNet.Tree V) (c : ℕ) (z : ℤ) (r : Sym2 V → ℕ) :=
  (∀ e ∈ D ∩ keys t, 1 ≤ r e ∧ (io = true → w e ≤ r e)) ∧
  ((D ∩ keys t).filter (fun e => r e ≠ w e)).card ≤ c ∧
  Hits (eval false (view D r t) 0) (floorLen z)

lemma combine_edits {s : Bool} {a b : Sym2 V → ℕ} {i : ℕ} {x y : ℤ}
    (dis : Disjoint (keys p) (keys q)) (l : i ≤ c)
    (tr : if s then Tri x y z else x = z ∧ y = z)
    (A : Edited D w io p i x a) (B : Edited D w io q (c-i) y b) :
    Edited D w io (node s p q) c z (mix p a b) := by
  obtain ⟨ha,ua,ta⟩ := A
  obtain ⟨hb,ub,tb⟩ := B
  have e : keys (node s p q) = keys p ∪ keys q := by cases s <;> rfl
  have eqp : ∀ e ∈ keys p, mix p a b e = a e := fun e m => if_pos m
  have eqq : ∀ e ∈ keys q, mix p a b e = b e := fun e m => if_neg (disjoint_right.mp dis m)
  unfold Edited
  rw [e]
  refine ⟨?_,?_,?_⟩
  · intro j h
    obtain ⟨k,m⟩ := mem_inter.mp h
    rcases mem_union.mp m with l|l
    · rw [eqp _ l]; exact ha _ (mem_inter.mpr ⟨k,l⟩)
    · rw [eqq _ l]; exact hb _ (mem_inter.mpr ⟨k,l⟩)
  · let X := (D ∩ keys p).filter (fun e => a e ≠ w e)
    let Y := (D ∩ keys q).filter (fun e => b e ≠ w e)
    have t : ((D ∩ (keys p ∪ keys q)).filter (fun e => mix p a b e ≠ w e)) ⊆ X ∪ Y := by
      intro j h
      obtain ⟨u,k⟩ := mem_filter.mp h
      obtain ⟨v,m⟩ := mem_inter.mp u
      rcases mem_union.mp m with l|l
      · rw [eqp _ l] at k
        exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨v,l⟩,k⟩)
      · rw [eqq _ l] at k
        exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨v,l⟩,k⟩)
    exact (card_le_card t).trans ((card_union_le X Y).trans
      ((Nat.add_le_add ua ub).trans (by omega)))
  · obtain ⟨I,m,h⟩ := ta
    obtain ⟨J,k,g⟩ := tb
    cases s
    · change x = z ∧ y = z at tr
      obtain ⟨rfl,rfl⟩ := tr
      simp only [node,Bool.false_eq_true,if_false,view,same p eqp,same q eqq,eval]
      exact (combine_iff _ _ _ _ _).mpr ⟨0,le_rfl,I,m,J,k,(meet_iff _).mpr ⟨h,g⟩⟩
    · simp only [node,if_true,view,same p eqp,same q eqq,eval]
      exact (combine_iff _ _ _ _ _).mpr ⟨0,le_rfl,I,m,J,k,
        (star_iff I J (good_of_mem h) (good_of_mem g) _).mpr ⟨_,_,h,g,lifted x y z tr⟩⟩

lemma children (s : Bool) (P Q : Table) (l : c < M)
    (a : ∀ i < M, SortedOut (read P i)) (b : ∀ i < M, SortedOut (read Q i))
    (h : Contains (read (make (op s) M P Q) c) z) :
    let k := select s P Q c z
    k.1 ≤ c ∧ Contains (read P k.1) k.2.1 ∧ Contains (read Q (c-k.1)) k.2.2 ∧
    (if s then Tri k.2.1 k.2.2 z else k.2.1 = z ∧ k.2.2 = z) := by
  obtain ⟨k,e,u,m,n,t⟩ := found s P Q l z h
  unfold select
  rw [e]
  cases s
  · change has (both k.a k.b) z = true at t
    rw [has_iff,both_spec,meet_iff] at t
    exact ⟨u,⟨_,m,t.1⟩,⟨_,n,t.2⟩,rfl,rfl⟩
  · obtain ⟨x,y,g⟩ := witness k.a k.b z
      ((valid_iff _).mpr ((a k.budget (by omega)).1 k.a m))
      ((valid_iff _).mpr ((b (c-k.budget) (by omega)).1 k.b n)) t
    exact ⟨u,⟨_,m,(has_iff _ _).mp x⟩,⟨_,n,(has_iff _ _).mp y⟩,g⟩

def Works (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (io : Bool) (M : ℕ) (t : TaggedNet.Tree V) :=
  ∀ c < M, ∀ z : ℤ, Contains (read (tab D w io M t) c) z →
    Edited D w io t c z (rebuild D w io M t c z)

lemma step (s : Bool) (hw : ∀ e ∈ D, 1 ≤ w e) (dis : Disjoint (keys p) (keys q))
    (a : Works D w io M p) (b : Works D w io M q) : Works D w io M (node s p q) := by
  intro c l z h
  let P := tab D w io M p
  let Q := tab D w io M q
  have eq : tab D w io M (node s p q) = make (op s) M P Q := by cases s <;> rfl
  rw [eq] at h
  let k := select s P Q c z
  obtain ⟨i,x,y,r⟩ := children s P Q l (fun t u => (implements D w hw io M p t u).1)
    (fun t u => (implements D w hw io M q t u).1) h
  have g := combine_edits (s:=s) (x:=k.2.1) (y:=k.2.2) (z:=z) dis i r
    (a _ (i.trans_lt l) _ x) (b _ ((Nat.sub_le _ _).trans_lt l) _ y)
  cases s <;> exact g

lemma leaf (x y : V) (hw : ∀ e ∈ D, 1 ≤ w e) : Works D w io M (.tip x y) := by
  intro c l z h
  simp only [tab,lookup l] at h
  have k := (IntegerBands.cons _ _ _).mp h
  have m := k.resolve_right (by simp [Contains])
  unfold Edited
  simp only [keys,rebuild,view]
  by_cases e : s(x,y) ∈ D
  · have pos := hw _ e
    have nn : w s(x,y) ≠ 0 := Nat.ne_of_gt pos
    have ok : (io = true → w s(x,y) ≤ floorLen z) ∧ (c = 0 → floorLen z = w s(x,y)) := by
      cases io <;> cases c <;> simp [e,leafBin,nn,Mem,band] at m ⊢ <;>
        (try norm_cast at m) <;> unfold floorLen <;> omega
    simp only [if_pos e,inter_singleton_of_mem e,eval]
    refine ⟨?_,?_,?_⟩
    · intro j t
      rw [mem_singleton] at t; subst j
      exact ⟨le_max_left _ _,ok.1⟩
    · by_cases z0 : c = 0
      · rw [filter_eq_empty_iff.mpr (by intro j hj; rw [mem_singleton] at hj; subst j; exact not_not.mpr (ok.2 z0)),card_empty]; exact Nat.zero_le _
      · exact (card_filter_le _ _).trans (by rw [card_singleton]; omega)
    · simp [Hits,Mem]
  · simp [e,eval,Hits,Mem]

theorem works (hw : ∀ e ∈ D, 1 ≤ w e) {t : TaggedNet.Tree V} {S u v}
    (h : TaggedNet.Valid t S u v) : Works D w io M t := by
  induction h with
  | tip => exact leaf _ _ hw
  | par _ _ _ d l r => exact step false hw d l r
  | ser _ _ _ _ d l r => exact step true hw d l r

end Gilbert.Rebuild
#print axioms Gilbert.Rebuild.works
