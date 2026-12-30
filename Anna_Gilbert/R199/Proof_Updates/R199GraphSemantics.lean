import R199Scalar
import R199Size
namespace R199GraphSemantics
open GilbertCliqueCut R199Repaired R199Support R199Scalar R199Size
variable {I : Inst} {α : Type}

def Adj (u v : RV I) : Prop :=
  ∃ e : RE I, rvalid e ∧ SameRPair u v (rsrc e) (rdst e)

theorem adj_symm {u v : RV I} (h : Adj u v) : Adj v u := by
  obtain ⟨e,he,h⟩ := h
  refine ⟨e,he,?_⟩
  rcases h with h|h
  · exact Or.inr ⟨h.2,h.1⟩
  · exact Or.inl ⟨h.2,h.1⟩

theorem adj_ne {u v : RV I} (h : Adj u v) : u ≠ v := by
  obtain ⟨e,he,h⟩ := h
  intro huv
  apply rvalid_ne he
  rcases h with h|h
  · exact h.1.symm.trans (huv.trans h.2)
  · exact h.2.symm.trans (huv.symm.trans h.1)

theorem adj_finite {u v : RV I} (h : Adj u v) :
    u ∈ allRVertices I ∧ v ∈ allRVertices I := by
  obtain ⟨e,he,h⟩ := h
  have hh := re_endpoints_finite e he
  rcases h with h|h
  · exact ⟨h.1 ▸ hh.1,h.2 ▸ hh.2⟩
  · exact ⟨h.1 ▸ hh.2,h.2 ▸ hh.1⟩

noncomputable def edgeAt {u v : RV I} (h : Adj u v) : RE I := Classical.choose h

theorem edgeAt_valid {u v : RV I} (h : Adj u v) : rvalid (edgeAt h) :=
  (Classical.choose_spec h).1

theorem edgeAt_pair {u v : RV I} (h : Adj u v) :
    SameRPair u v (rsrc (edgeAt h)) (rdst (edgeAt h)) :=
  (Classical.choose_spec h).2

theorem edgeAt_unique {u v : RV I} (h : Adj u v) (e : RE I) (he : rvalid e)
    (hp : SameRPair u v (rsrc e) (rdst e)) : edgeAt h = e := by
  apply repaired_pair_injective _ _ (edgeAt_valid h) he
  rcases edgeAt_pair h with ha|ha <;> rcases hp with hb|hb
  · exact Or.inl ⟨ha.1.symm.trans hb.1,ha.2.symm.trans hb.2⟩
  · exact Or.inr ⟨ha.1.symm.trans hb.1,ha.2.symm.trans hb.2⟩
  · exact Or.inr ⟨ha.2.symm.trans hb.2,ha.1.symm.trans hb.1⟩
  · exact Or.inl ⟨ha.2.symm.trans hb.2,ha.1.symm.trans hb.1⟩

noncomputable def pairWeight (w : RE I → α) {u v : RV I} (h : Adj u v) : α :=
  w (edgeAt h)

theorem pairWeight_edge (w : RE I → α) (e : RE I) (he : rvalid e)
    (h : Adj (rsrc e) (rdst e)) : pairWeight w h = w e := by
  unfold pairWeight
  rw [edgeAt_unique h e he (Or.inl ⟨rfl,rfl⟩)]

theorem pairWeight_symm (w : RE I → α) {u v : RV I} (h : Adj u v) :
    pairWeight w (adj_symm h) = pairWeight w h := by
  unfold pairWeight
  congr 1
  apply edgeAt_unique (adj_symm h) (edgeAt h) (edgeAt_valid h)
  rcases edgeAt_pair h with hh|hh
  · exact Or.inr ⟨hh.2,hh.1⟩
  · exact Or.inl ⟨hh.2,hh.1⟩

inductive GraphWalk (A : Scalar α) (w : RE I → α) : RV I → RV I → α → Prop
| nil (u) : GraphWalk A w u u (A.nat 0)
| step {u v z : RV I} {n : α} (p : GraphWalk A w u v n) (h : Adj v z) :
    GraphWalk A w u z (A.add n (pairWeight w h))

theorem graphWalk_iff_scalar (A : Scalar α) (w : RE I → α) {u v : RV I} {n : α} :
    GraphWalk A w u v n ↔ SWalk A w u v n := by
  constructor
  · intro p
    induction p with
    | nil => exact SWalk.nil _
    | step p h ih =>
      obtain hh|hh := edgeAt_pair h
      · exact SWalk.step (edgeAt h) (hh.1 ▸ ih) (edgeAt_valid h) hh.2
      · exact SWalk.back (edgeAt h) (hh.1 ▸ ih) (edgeAt_valid h) hh.2
  · intro p
    induction p with
    | nil => exact GraphWalk.nil _
    | step e p he hv ih =>
      let h : Adj (rsrc e) _ := ⟨e,he,Or.inl ⟨rfl,hv⟩⟩
      have hh : pairWeight w h = w e := by
        unfold pairWeight
        rw [edgeAt_unique h e he (Or.inl ⟨rfl,hv⟩)]
      exact hh ▸ GraphWalk.step ih h
    | back e p he hv ih =>
      let h : Adj (rdst e) _ := ⟨e,he,Or.inr ⟨rfl,hv⟩⟩
      have hh : pairWeight w h = w e := by
        unfold pairWeight
        rw [edgeAt_unique h e he (Or.inr ⟨rfl,hv⟩)]
      exact hh ▸ GraphWalk.step ih h

theorem scalar_reverse (A : Scalar α) (comm : ∀ x y, A.add x y = A.add y x)
    (w : RE I → α) {u v : RV I} {n : α} (p : SWalk A w u v n) :
    SWalk A w v u n := by
  induction p with
  | nil => exact SWalk.nil _
  | step e p he hv ih =>
    subst hv
    have one := SWalk.back e (SWalk.nil (A:=A) (w:=w) (rdst e)) he rfl
    have hh := scalar_walk_append A w one ih
    simpa [comm (A.nat 0) (w e),A.add_zero,comm (w e)] using hh
  | back e p he hv ih =>
    subst hv
    have one := SWalk.step e (SWalk.nil (A:=A) (w:=w) (rsrc e)) he rfl
    have hh := scalar_walk_append A w one ih
    simpa [comm (A.nat 0) (w e),A.add_zero,comm (w e)] using hh

def GraphConsistency (A : Scalar α) (w : RE I → α) : Prop :=
  ∀ u v (h : Adj u v) n, GraphWalk A w u v n → A.le (pairWeight w h) n

theorem graph_consistency_iff (A : Scalar α) (comm : ∀ x y, A.add x y = A.add y x)
    (w : RE I → α) : GraphConsistency A w ↔ SConsistent A w := by
  constructor
  · intro h e he n p
    let he' : Adj (rsrc e) (rdst e) := ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩
    have hh := h _ _ he' n ((graphWalk_iff_scalar A w).mpr p)
    rwa [pairWeight_edge w e he he'] at hh
  · intro h u v he n p
    rcases edgeAt_pair he with hh|hh
    · exact h (edgeAt he) (edgeAt_valid he) n (hh.2 ▸ hh.1 ▸ (graphWalk_iff_scalar A w).mp p)
    · have q := scalar_reverse A comm w ((graphWalk_iff_scalar A w).mp p)
      exact h (edgeAt he) (edgeAt_valid he) n (hh.1 ▸ hh.2 ▸ q)

theorem cast_injective (A : Scalar α) {a b : Nat} (h : A.nat a = A.nat b) : a=b := by
  have ha := (A.cast_le a a).mpr (Nat.le_refl a)
  have hb := (A.cast_le b b).mpr (Nat.le_refl b)
  exact Nat.le_antisymm ((A.cast_le a b).mp (h ▸ ha)) ((A.cast_le b a).mp (h.symm ▸ hb))

def ExactGraphRepair (A : Scalar α) (F : List (RE I)) (w : RE I → α) : Prop :=
  F.length ≤ I.K ∧ F.Nodup ∧
    (∀ e, e ∈ F ↔ rvalid e ∧ w e ≠ A.nat (wt e)) ∧
    (∀ e, rvalid e → A.le (A.nat 0) (w e)) ∧ GraphConsistency A w

def ExactGraphIO (A : Scalar α) (F : List (RE I)) (w : RE I → α) : Prop :=
  ExactGraphRepair A F w ∧ (∀ e, rvalid e →
    A.le (A.nat (wt e)) (w e) ∧ A.le (A.nat 2) (w e) ∧ A.le (w e) (A.nat (2*I.ell+5)))

theorem scalar_exact_support (A : Scalar α) {F : List (RE I)} {w : RE I → α}
    (h : SRepair A F w) :
    ∃ G : List (RE I), SRepair A G w ∧ G.Nodup ∧
      (∀ e, e ∈ G ↔ rvalid e ∧ w e ≠ A.nat (wt e)) := by
  classical
  let ok : RE I → Bool := fun e => decide (rvalid e ∧ w e ≠ A.nat (wt e))
  let G := clean ok F
  have hm : ∀ e, e ∈ G ↔ rvalid e ∧ w e ≠ A.nat (wt e) := by
    intro e
    rw [clean_mem]
    simp only [ok,decide_eq_true_eq]
    constructor
    · exact And.right
    · intro he
      have hh : e ∈ F := by
        by_cases hf : e ∈ F
        · exact hf
        · exact False.elim (he.2 (h.2.1 e he.1 hf))
      exact ⟨hh,he⟩
  refine ⟨G,⟨Nat.le_trans (clean_len ok F) h.1,?_,h.2.2⟩,clean_nodup ok F,hm⟩
  intro e hv hn
  by_cases he : w e=A.nat (wt e)
  · exact he
  · exact False.elim (hn ((hm e).mpr ⟨hv,he⟩))

theorem normalize_graph_repair (A : Scalar α) (comm : ∀ x y, A.add x y = A.add y x)
    {F : List (RE I)} {w : RE I → α} (h : SRepair A F w)
    (hn : ∀ e, rvalid e → A.le (A.nat 0) (w e)) :
    ∃ G : List (RE I), ExactGraphRepair A G w := by
  obtain ⟨G,hG,hnd,hm⟩ := scalar_exact_support A h
  exact ⟨G,hG.1,hnd,hm,hn,(graph_consistency_iff A comm w).mpr hG.2.2⟩

theorem graph_to_scalar (A : Scalar α) (comm : ∀ x y, A.add x y = A.add y x)
    {F : List (RE I)} {w : RE I → α} (h : ExactGraphRepair A F w) : SRepair A F w := by
  refine ⟨h.1,?_,(graph_consistency_iff A comm w).mp h.2.2.2.2⟩
  intro e he hn
  by_cases hh : w e=A.nat (wt e)
  · exact hh
  · exact False.elim (hn ((h.2.2.1 e).mpr ⟨he,hh⟩))

theorem clique_exact_graph_io (A : Scalar α) (comm : ∀ x y, A.add x y = A.add y x)
    (h : I.Clique) : ∃ (F : List (RE I)) (w : RE I → Nat),
      ExactGraphIO A F (fun e => A.nat (w e)) := by
  obtain ⟨F,w,hio,hnd,hm,hb⟩ := clique_integer_repair_exact_support h
  have hs := cast_integer_io A hio
  refine ⟨F,w,⟨⟨hs.1.1,hnd,?_,fun e he => (A.cast_le 0 (w e)).mpr (Nat.zero_le _),
    (graph_consistency_iff A comm _).mpr hs.1.2.2⟩,?_⟩⟩
  · intro e
    rw [hm]
    exact and_congr_right (fun _ => ⟨fun hne he => hne (cast_injective A he),
      fun hne he => hne (congrArg A.nat he)⟩)
  · intro e he
    exact ⟨hs.2 e he,(A.cast_le _ _).mpr (hb e he).1,(A.cast_le _ _).mpr (hb e he).2⟩

theorem full_graph_reduction (A : Scalar α) (comm : ∀ x y, A.add x y = A.add y x)
    (I : Inst) :
    (I.Clique ↔ ∃ F : List (E I), Cut F) ∧
    (I.Clique ↔ ∃ (F : List (RE I)) (w : RE I → α), ExactGraphRepair A F w) ∧
    (I.Clique ↔ ∃ (F : List (RE I)) (w : RE I → Nat), ExactGraphIO A F (fun e => A.nat (w e))) := by
  constructor
  · exact clique_iff_cut I
  · constructor
    · constructor
      · intro h
        obtain ⟨F,w,hw⟩ := clique_exact_graph_io A comm h
        exact ⟨F,fun e => A.nat (w e),hw.1⟩
      · intro ⟨F,w,hw⟩
        exact clique_of_cut (cut_of_scalar_repair A (graph_to_scalar A comm hw))
    · exact ⟨clique_exact_graph_io A comm,fun ⟨F,w,h⟩ =>
        clique_of_cut (cut_of_scalar_repair A (graph_to_scalar A comm h.1))⟩

#print axioms adj_symm
#print axioms adj_ne
#print axioms adj_finite
#print axioms edgeAt_unique
#print axioms pairWeight_symm
#print axioms graphWalk_iff_scalar
#print axioms scalar_reverse
#print axioms graph_consistency_iff
#print axioms scalar_exact_support
#print axioms normalize_graph_repair
#print axioms graph_to_scalar
#print axioms clique_exact_graph_io
#print axioms full_graph_reduction
end R199GraphSemantics
