import R199Repaired
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R199Size
open GilbertCliqueCut R199Physical R199Repaired
variable {I : Inst}

theorem flatMap_bound {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length*B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have hl := ih (fun a ha => h a (by simp [ha]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul]
    omega

theorem flatMap_exact {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ l, (f x).length = B) : (l.flatMap f).length = l.length*B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have hl := ih (fun a ha => h a (by simp [ha]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul]
    omega

def allOrdered (I : Inst) : List (Pair I) :=
  (List.finRange I.k).flatMap fun a => (List.finRange I.k).map (fun b => (a,b))

def allDiag (I : Inst) : List (Pair I) :=
  (List.finRange I.k).map (fun a => (a,a))

def allReverse (I : Inst) : List (Pair I) :=
  (allPairs I).map fun p => (p.2,p.1)

theorem ordered_mem (p : Pair I) : p ∈ allOrdered I := by
  unfold allOrdered
  exact List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2,List.mem_finRange _,rfl⟩⟩

theorem allOrdered_nodup (I : Inst) : (allOrdered I).Nodup := by
  unfold allOrdered
  apply nodup_flatMap _ (List.nodup_finRange _)
  · intro p _
    exact nodup_map _ (fun a b h => congrArg Prod.snd h) (List.nodup_finRange _)
  · intro a b _ _ h z ha hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j',_,he⟩ := List.mem_map.mp hb
    exact h (congrArg Prod.fst he).symm

theorem rev_mem (p : Pair I) : p ∈ allReverse I ↔ p.2<p.1 := by
  unfold allReverse
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := List.mem_map.mp h
    subst p
    exact mem_allPairs.mp hq
  · intro h
    exact List.mem_map.mpr ⟨(p.2,p.1),mem_allPairs.mpr h,by cases p; rfl⟩

theorem diag_mem (p : Pair I) : p ∈ allDiag I ↔ p.1=p.2 := by
  unfold allDiag
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := List.mem_map.mp h
    subst p; rfl
  · intro h
    exact List.mem_map.mpr ⟨p.1,List.mem_finRange _,by cases p; simp_all⟩

theorem split_pairs_nodup (I : Inst) :
    (allPairs I ++ allReverse I ++ allDiag I).Nodup := by
  have hr : (allReverse I).Nodup := by
    unfold allReverse
    apply nodup_map
    · intro a b h
      apply Prod.ext
      · exact congrArg Prod.snd h
      · exact congrArg Prod.fst h
    · exact allPairs_nodup I
  have hd : (allDiag I).Nodup := by
    unfold allDiag
    exact nodup_map _ (fun a b h => congrArg Prod.fst h) (List.nodup_finRange _)
  rw [List.nodup_append,List.nodup_append]
  refine ⟨⟨allPairs_nodup I,hr,?_⟩,hd,?_⟩
  · intro a ha b hb he
    subst b
    have h1 := mem_allPairs.mp ha
    have h2 := (rev_mem a).mp hb
    omega
  · intro a ha b hb he
    subst b
    have h1 := (diag_mem a).mp hb
    rcases List.mem_append.mp ha with ha|ha
    · have h2 := mem_allPairs.mp ha; omega
    · have h2 := (rev_mem a).mp ha; omega

theorem split_pairs_cover (I : Inst) (p : Pair I) :
    p ∈ allPairs I ++ allReverse I ++ allDiag I := by
  by_cases h : p.1<p.2
  · exact List.mem_append_left _ (List.mem_append_left _ (mem_allPairs.mpr h))
  by_cases h' : p.2<p.1
  · exact List.mem_append_left _ (List.mem_append_right _ ((rev_mem p).mpr h'))
  have he : p.1=p.2 := by omega
  exact List.mem_append_right _ ((diag_mem p).mpr he)

theorem ordered_pair_count (I : Inst) : (allOrdered I).length=I.k*I.k := by
  unfold allOrdered
  rw [flatMap_exact _ _ I.k]
  · simp
  · intro a ha; simp

theorem color_pair_count (I : Inst) : 2*(allPairs I).length+I.k=I.k*I.k := by
  have h1 := List.Nodup.length_le_of_subset (split_pairs_nodup I)
    (fun p _ => ordered_mem p)
  have h2 := List.Nodup.length_le_of_subset (allOrdered_nodup I)
    (fun p _ => split_pairs_cover I p)
  have h3 := ordered_pair_count I
  simp [allReverse,allDiag] at h1 h2
  omega

theorem gadget_count (I : Inst) : (allGads I).length=(allPairs I).length*(I.k+1) := by
  unfold allGads
  apply flatMap_exact
  intro p hp; simp

theorem budget_polynomial (I : Inst) : I.K=(I.k*I.k-I.k)*(I.k+1)+I.k := by
  have hc := color_pair_count I
  have hEq : 2*(allPairs I).length=I.k*I.k-I.k := by omega
  unfold Inst.K
  rw [gadget_count,←Nat.mul_assoc,hEq]

theorem hard_count (I : Inst) : (allHard I).length=(allGads I).length*(4*I.m+3) := by
  unfold allHard
  apply flatMap_exact
  intro g hg
  simp [forGad]
  omega

theorem hard_length_le_A (e : HE I) : len e≤I.A := by
  have hm := I.hm
  cases e with
  | start g => simp [len,Inst.A]; omega
  | fin g => simp [len,Inst.A]; omega
  | byp g r => have hh := r.isLt; simp [len,Inst.A]; omega
  | jump g j => simp [len]
  | enda g r => simp [len]; omega
  | endb g r => simp [len]; omega

theorem edge_bound (I : Inst) : (allEdges I).length ≤
    (allGads I).length*(2*I.m+1)+I.u+(allHard I).length*((I.K+1)*I.A) := by
  unfold allEdges
  have ha := flatMap_bound (allGads I) (fun g => (List.range (2*I.m+1)).map (E.ce g))
    (2*I.m+1) (by intros; simp)
  have hh := flatMap_bound (allHard I)
    (fun e => (List.finRange (I.K+1)).flatMap fun c => (List.range (len e)).map (E.hard e c))
    ((I.K+1)*I.A) (by
      intro e he
      have hb := flatMap_bound (List.finRange (I.K+1))
        (fun c => (List.range (len e)).map (E.hard e c)) I.A
        (by intro c hc; simpa using hard_length_le_A e)
      simpa using hb)
  simp only [List.length_append,List.length_finRange,List.length_map]
  omega

theorem vertex_bound (I : Inst) : (allVertices I).length ≤
    2+I.u+(allGads I).length*(2*I.m+2)+(allHard I).length*((I.K+1)*I.A) := by
  have ha := flatMap_bound (allGads I)
    (fun g => (List.range (2*I.m+2)).map fun i => V.main (.c g i))
    (2*I.m+2) (by intros; simp)
  have hh := flatMap_bound (allHard I)
    (fun e => (List.finRange (I.K+1)).flatMap fun c =>
      (List.range (len e)).filterMap fun i => if i=0 then none else some (V.inner e c i))
    ((I.K+1)*I.A) (by
      intro e he
      have hb := flatMap_bound (List.finRange (I.K+1))
        (fun c => (List.range (len e)).filterMap fun i => if i=0 then none else some (V.inner e c i)) I.A
        (by intro c hc
            have hb := List.length_filterMap_le (fun i => if i=0 then none else some (V.inner e c i)) (List.range (len e))
            simp only [List.length_range] at hb
            exact Nat.le_trans hb (hard_length_le_A e))
      simpa using hb)
  unfold allVertices allMain
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_finRange]
  omega

theorem repaired_edge_bound (I : Inst) : (allREdges I).length ≤
    (allGads I).length*(2*I.m+1)+I.u+(allHard I).length*((I.K+1)*I.A)+3*(I.K+1) := by
  unfold allREdges
  have ha := flatMap_exact (List.finRange (I.K+1))
    (fun j => [RE.pend j false,RE.pend j true,RE.heavy j]) 3 (by intros; rfl)
  have hb := edge_bound I
  simp only [List.length_append,List.length_map]
  rw [ha]
  simp only [List.length_finRange]
  omega

theorem repaired_vertex_bound (I : Inst) : (allRVertices I).length ≤
    2+I.u+(allGads I).length*(2*I.m+2)+(allHard I).length*((I.K+1)*I.A)+2*(I.K+1) := by
  unfold allRVertices
  have ha := flatMap_exact (List.finRange (I.K+1))
    (fun j => [RV.leaf j false,RV.leaf j true]) 2 (by intros; rfl)
  have hb := vertex_bound I
  simp only [List.length_append,List.length_map]
  rw [ha]
  simp only [List.length_finRange]
  omega

#print axioms flatMap_bound
#print axioms flatMap_exact
#print axioms ordered_mem
#print axioms allOrdered_nodup
#print axioms rev_mem
#print axioms diag_mem
#print axioms split_pairs_nodup
#print axioms split_pairs_cover
#print axioms ordered_pair_count
#print axioms color_pair_count
#print axioms gadget_count
#print axioms budget_polynomial
#print axioms hard_count
#print axioms hard_length_le_A
#print axioms edge_bound
#print axioms vertex_bound
#print axioms repaired_edge_bound
#print axioms repaired_vertex_bound
end R199Size

