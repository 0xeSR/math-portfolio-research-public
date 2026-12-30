import ACSKGraphBridge
import ACSKPrefix
namespace ACSKGraph
open Finset
noncomputable section

def excV (N q k P : ℕ) (hN : q+4*k<N) (i : Fin q) : V N P :=
  .h ⟨i.val, by omega⟩
def ordV (N q k P : ℕ) (hN : q+4*k<N) (i : Fin k) : V N P :=
  .h ⟨q+i.val, by omega⟩

def uNeighbors (N q k P : ℕ) (hN : q+4*k<N) : List (V N P) :=
  (List.finRange q).map (excV N q k P hN) ++
    (.v :: (List.finRange k).map (ordV N q k P hN))

lemma u_exc (N q k P : ℕ) (hN : q+4*k<N) (M : ℝ) (i : Fin q) :
    (initialGraph N q k P hN M).weight .u (excV N q k P hN i) = 1 ∧
    (initialGraph N q k P hN M).count .u (excV N q k P hN i) = k :=
  source_initial_graph_exact N q k P hN M (.inr (.inr (.inl i))) _ _ rfl

lemma u_ord (N q k P : ℕ) (hN : q+4*k<N) (M : ℝ) (i : Fin k) :
    (initialGraph N q k P hN M).weight .u (ordV N q k P hN i) = 2 ∧
    (initialGraph N q k P hN M).count .u (ordV N q k P hN i) = k :=
  source_initial_graph_exact N q k P hN M (.inr (.inr (.inr (.inl i)))) _ _ rfl

lemma u_v (N q k P : ℕ) (hN : q+4*k<N) (M : ℝ) :
    (initialGraph N q k P hN M).weight .u .v = 2 ∧
    (initialGraph N q k P hN M).count .u .v = k :=
  source_initial_graph_exact N q k P hN M (.inr (.inr (.inr (.inr (.inl ()))))) _ _ rfl

theorem grouped_u_exact (N q k P : ℕ) (hN : q+4*k<N) (M : ℝ) :
    ACSK.grouped (initialGraph N q k P hN M) .u (uNeighbors N q k P hN) =
    (List.finRange q).map (fun i => ⟨excV N q k P hN i, 1, k⟩) ++
    (⟨.v,2,k⟩ :: (List.finRange k).map (fun i => ⟨ordV N q k P hN i,2,k⟩)) := by
  simp only [ACSK.grouped,uNeighbors,List.map_append,List.map_map,List.map_cons,
    Function.comp_def,(u_v N q k P hN M).1,(u_v N q k P hN M).2,
    (u_exc N q k P hN M _).1,(u_exc N q k P hN M _).2,
    (u_ord N q k P hN M _).1,(u_ord N q k P hN M _).2]

theorem u_neighbors_complete (N q k P : ℕ) (hN : q+4*k<N) (x : V N P) :
    x ∈ uNeighbors N q k P hN ↔ (supportGraph N q k P hN).Adj .u x := by
  classical
  constructor
  · intro h
    simp [uNeighbors] at h
    rcases h with (⟨i,rfl⟩|rfl|⟨i,rfl⟩)
    · exact adj_of_edge N q k P hN (.inr (.inr (.inl i))) _ _ rfl
    · exact adj_of_edge N q k P hN (.inr (.inr (.inr (.inr (.inl ()))))) _ _ rfl
    · exact adj_of_edge N q k P hN (.inr (.inr (.inr (.inl i)))) _ _ rfl
  · intro h
    change (SimpleGraph.fromEdgeSet (edges N q k P hN : Set _)).Adj .u x at h
    rw [SimpleGraph.fromEdgeSet_adj] at h
    obtain ⟨e,_,he⟩ := Finset.mem_image.mp h.1
    have hu : V.u ∈ endpoint N q k P hN e := by rw [he]; exact Sym2.mem_mk_left _ _
    rcases e with e|e|e|e|e|e|e|e
    all_goals simp [endpoint,Sym2.mem_map,Sym2.mem_iff] at hu
    all_goals simp [endpoint,Sym2.eq_iff] at he
    all_goals simp [uNeighbors,excV,ordV,←he]

/-- Relabel the abstract prefix vertex labels in the actual graph. -/
def uLabel (N q k P : ℕ) (hN : q+4*k<N) : ACSK.UVertex → V N P
  | .inl i => if hi:i<N then .h ⟨i,hi⟩ else .v
  | .inr none => .v
  | .inr (some i) => if hi:q+i<N then .h ⟨q+i,hi⟩ else .v

def uMapGroup (N q k P : ℕ) (hN : q+4*k<N) (g : ACSK.Group ACSK.UVertex) :
    ACSK.Group (V N P) := ⟨uLabel N q k P hN g.vertex,g.weight,g.multiplicity⟩

lemma abstract_prefix_list (k r l : ℕ) :
    ACSK.uGroups k r l = (List.range r).map (fun i => ACSK.uGroup k (l+i)) ++
      (ACSK.vGroup k :: ACSK.wGroups k) := by
  induction r generalizing l with
  | zero => simp [ACSK.uGroups]
  | succ r ih =>
    rw [ACSK.uGroups,ih,List.range_succ_eq_map]
    simp [List.map_map,Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]


theorem actual_u_matches_prefix (N q k P : ℕ) (hN : q+4*k<N) (M : ℝ) :
    ACSK.grouped (initialGraph N q k P hN M) .u (uNeighbors N q k P hN) =
      (ACSK.uGroups k q 0).map (uMapGroup N q k P hN) := by
  rw [grouped_u_exact,abstract_prefix_list]
  simp only [Nat.zero_add,ACSK.wGroups,List.map_append,List.map_cons,List.map_map,
    Function.comp_def]
  rw [← List.map_coe_finRange_eq_range (n:=q), ← List.map_coe_finRange_eq_range (n:=k)]
  simp only [List.map_map,Function.comp_def]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hiN : i.val<N := by omega
    simp [uMapGroup,ACSK.uGroup,uLabel,excV,hiN]
  · congr 1
    apply List.map_congr_left
    intro i hi
    have hiN:q+i.val<N := by omega
    simp [uMapGroup,uLabel,ordV,hiN]


theorem u_neighbors_nodup (N q k P : ℕ) (hN : q+4*k<N) :
    (uNeighbors N q k P hN).Nodup := by
  have he : Function.Injective (excV N q k P hN) := by
    intro i j hij
    simp [excV,Fin.ext_iff] at hij
    exact Fin.ext hij
  have ho : Function.Injective (ordV N q k P hN) := by
    intro i j hij
    simp [ordV,Fin.ext_iff] at hij
    exact Fin.ext hij
  rw [uNeighbors,List.nodup_append]
  refine ⟨(List.nodup_finRange q).map he,?_,?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_,(List.nodup_finRange k).map ho⟩
    simp [ordV]
  · intro x hx y hy
    simp only [List.mem_map] at hx
    rcases hx with ⟨i,hi,rfl⟩
    simp [ordV,excV] at hy ⊢
    rcases hy with rfl|⟨a,rfl⟩
    · simp
    · intro h
      have hv := congrArg Fin.val (V.h.inj h)
      change i.val = q+a.val at hv
      have hiq := i.isLt
      omega

#print axioms u_neighbors_nodup

#print axioms actual_u_matches_prefix

#print axioms grouped_u_exact
#print axioms u_neighbors_complete
#print axioms abstract_prefix_list
end
end ACSKGraph
