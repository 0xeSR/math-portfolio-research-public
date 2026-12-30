import Q2PlanConstruct
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2RawDecomp
open Q2GraphGlue Q2GraphNames Q2GraphWalk Q2IntervalPlan Q2PlanConstruct

def bagAt {U : Type} (bags : List (List U)) (i : Nat) : List U := bags.getD i []

theorem bagAt_out {U : Type} (bags : List (List U)) (i : Nat) (h : bags.length≤i) :
    bagAt bags i=[] := by
  unfold bagAt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
  rfl

theorem bagAt_mem {U : Type} (bags : List (List U)) (i : Nat) (h : i<bags.length) :
    bagAt bags i∈bags := by
  unfold bagAt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  exact List.getElem_mem h

structure Raw (U : Type) where
  vertices : List U
  vertices_nodup : vertices.Nodup
  bags : List (List U)
  edges : List (Edge U)
  width : ∀ b∈bags,b.length≤4
  vertex_cover : ∀ u∈vertices,∃ i,u∈bagAt bags i
  contiguous : ∀ u∈vertices,∀ i j k,i≤j→j≤k→u∈bagAt bags i→u∈bagAt bags k→u∈bagAt bags j
  edge_ends : ∀ e∈edges,e.left∈vertices ∧ e.right∈vertices
  edge_cover : ∀ e∈edges,∃ i,e.left∈bagAt bags i ∧ e.right∈bagAt bags i
  no_loops : ∀ e∈edges,e.left≠e.right

theorem occurrence_bounded {U : Type} (D : Raw U) (u : U) (i : Nat)
    (h : u∈bagAt D.bags i) : i<D.bags.length := by
  by_cases hi : i<D.bags.length
  · exact hi
  · rw [bagAt_out D.bags i (by omega)] at h
    simp at h

theorem exists_greatest (P : Nat→Prop) (N : Nat) (hb : ∀ n,P n→n≤N)
    (hex : ∃ n,P n) : ∃ n,P n ∧ ∀ m,P m→m≤n := by
  classical
  induction N with
  | zero =>
    obtain ⟨n,hn⟩ := hex
    have hh := hb n hn
    have he : n=0 := by omega
    subst n
    exact ⟨0,hn,hb⟩
  | succ N ih =>
    by_cases h : P (N+1)
    · exact ⟨N+1,h,hb⟩
    · apply ih
      intro n hn
      have hh := hb n hn
      have hne : n≠N+1 := fun he => h (he ▸ hn)
      omega

noncomputable def first {U : Type} (D : Raw U) (u : U) : Nat := by
  classical
  exact if h : u∈D.vertices then
    Classical.choose (exists_least (fun i=>u∈bagAt D.bags i) (D.vertex_cover u h))
    else 0

noncomputable def last {U : Type} (D : Raw U) (u : U) : Nat := by
  classical
  exact if h : u∈D.vertices then
    Classical.choose (exists_greatest (fun i=>u∈bagAt D.bags i) D.bags.length
      (fun i hi => Nat.le_of_lt (occurrence_bounded D u i hi)) (D.vertex_cover u h))
    else 0

theorem first_spec {U : Type} (D : Raw U) (u : U) (hu : u∈D.vertices) :
    u∈bagAt D.bags (first D u) ∧ ∀ i,u∈bagAt D.bags i→first D u≤i := by
  classical
  unfold first
  rw [dif_pos hu]
  exact Classical.choose_spec (exists_least (fun i=>u∈bagAt D.bags i) (D.vertex_cover u hu))

theorem last_spec {U : Type} (D : Raw U) (u : U) (hu : u∈D.vertices) :
    u∈bagAt D.bags (last D u) ∧ ∀ i,u∈bagAt D.bags i→i≤last D u := by
  classical
  unfold last
  rw [dif_pos hu]
  exact Classical.choose_spec (exists_greatest (fun i=>u∈bagAt D.bags i) D.bags.length
      (fun i hi=>Nat.le_of_lt (occurrence_bounded D u i hi)) (D.vertex_cover u hu))

theorem contiguous_iff {U : Type} (D : Raw U) (u : U) (hu : u∈D.vertices) (i : Nat) :
    u∈bagAt D.bags i ↔ first D u≤i ∧ i≤last D u := by
  constructor
  · intro h
    exact ⟨(first_spec D u hu).2 _ h,(last_spec D u hu).2 _ h⟩
  · intro h
    exact D.contiguous u hu _ _ _ h.1 h.2 (first_spec D u hu).1 (last_spec D u hu).1

noncomputable def Raw.toDecomp {U : Type} (D : Raw U) : Decomp U where
  vertices := D.vertices
  vertices_nodup := D.vertices_nodup
  bags := bagAt D.bags
  edges := D.edges
  first := first D
  last := last D
  proper := fun u hu => (first_spec D u hu).2 _ (last_spec D u hu).1
  interval := contiguous_iff D
  width := by
    intro i
    by_cases h : i<D.bags.length
    · exact D.width _ (bagAt_mem D.bags i h)
    · rw [bagAt_out D.bags i (by omega)]
      simp
  edge_ends := D.edge_ends
  edge_cover := D.edge_cover
  no_loops := D.no_loops

theorem raw_graph_run {U : Type} [DecidableEq U] (D : Raw U) :
    ∃ A : Fin 3→Sum U (Fin 3),∃ p : NamedPlan (Sum U (Fin 3)) A,
      p.good ∧ p.names.length=3+D.vertices.length ∧
      ∀ io : Bool, ∀ budget : Nat,
      (∃ c t,c≤budget ∧ Reach (p.schedule.toSchedule io) c t) ↔
      ∃ w,WeightRepair io D.edges budget w :=
  decomp_graph_run D.toDecomp

#print axioms occurrence_bounded
#print axioms exists_greatest
#print axioms contiguous_iff
#print axioms raw_graph_run
end Q2RawDecomp
