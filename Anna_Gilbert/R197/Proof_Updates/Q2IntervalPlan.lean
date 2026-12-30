import Q2GraphNames
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2IntervalPlan
open Q2GraphGlue Q2GraphNames

structure Decomp (U : Type) where
  vertices : List U
  vertices_nodup : vertices.Nodup
  bags : Nat→List U
  edges : List (Edge U)
  first : U→Nat
  last : U→Nat
  proper : ∀ u∈vertices, first u≤last u
  interval : ∀ u∈vertices, ∀ t, u∈bags t ↔ first u≤t ∧ t≤last u
  width : ∀ t,(bags t).length≤4
  edge_ends : ∀ e∈edges,e.left∈vertices ∧ e.right∈vertices
  edge_cover : ∀ e∈edges,∃ t,e.left∈bags t ∧ e.right∈bags t
  no_loops : ∀ e∈edges,e.left≠e.right

def ordered {U : Type} (D : Decomp U) : List U :=
  D.vertices.mergeSort (fun u v => D.first u ≤ D.first v)

theorem ordered_mem {U : Type} (D : Decomp U) (u : U) :
    u∈ordered D ↔ u∈D.vertices := by simp [ordered]

theorem ordered_nodup {U : Type} (D : Decomp U) : (ordered D).Nodup :=
  (List.mergeSort_perm D.vertices (fun u v => D.first u≤D.first v)).nodup_iff.mpr D.vertices_nodup

theorem ordered_pairwise {U : Type} (D : Decomp U) :
    (ordered D).Pairwise (fun u v => D.first u≤D.first v) := by
  unfold ordered
  apply List.Pairwise.imp (fun h => of_decide_eq_true h)
  apply List.pairwise_mergeSort
  · intro a b c hab hbc
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  · intro a b
    rcases Nat.le_total (D.first a) (D.first b) with h|h
    · simp [h]
    · simp [h]

def live {U : Type} (D : Decomp U) (P : List U) (x : U) : List U :=
  P.filter (fun v => D.first x≤D.last v)

theorem prefix_before {U : Type} (D : Decomp U) (P S : List U) (x : U)
    (he : ordered D=P++x::S) (v : U) (hv : v∈P) : D.first v≤D.first x := by
  have hp := ordered_pairwise D
  rw [he,List.pairwise_append] at hp
  exact hp.2.2 v hv x (by simp)

theorem live_in_bag {U : Type} (D : Decomp U) (P S : List U) (x : U)
    (he : ordered D=P++x::S) :
    ∀ v∈live D P x,v∈D.bags (D.first x) := by
  intro v hv
  have hh := List.mem_filter.mp hv
  have hv' : v∈D.vertices := (ordered_mem D v).mp (he.symm ▸ List.mem_append_left _ hh.1)
  exact (D.interval v hv' _).mpr
    ⟨prefix_before D P S x he v hh.1,of_decide_eq_true hh.2⟩

theorem live_bound {U : Type} (D : Decomp U) (P S : List U) (x : U)
    (he : ordered D=P++x::S) : (live D P x).length≤3 := by
  have hnd := ordered_nodup D
  rw [he,List.nodup_append] at hnd
  have hn : x∉P := by
    intro hx
    exact hnd.2.2 x hx x (by simp) rfl
  have hl : (live D P x).Nodup := List.Nodup.sublist List.filter_sublist hnd.1
  have hx0 : x∈D.vertices := (ordered_mem D x).mp (he.symm ▸ List.mem_append_right _ (by simp))
  have hxbag : x∈D.bags (D.first x) := (D.interval x hx0 _).mpr ⟨Nat.le_refl _,D.proper x hx0⟩
  have hN : (x::live D P x).Nodup := List.nodup_cons.mpr
    ⟨fun h => hn (List.mem_filter.mp h).1,hl⟩
  have hsub : x::live D P x ⊆ D.bags (D.first x) := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hxbag
    · exact live_in_bag D P S x he v hv
  have hlen := hN.length_le_of_subset hsub
  have h4 := D.width (D.first x)
  simp only [List.length_cons] at hlen
  omega

theorem earlier_neighbor_live {U : Type} (D : Decomp U) (P S : List U) (x : U)
    (_he : ordered D=P++x::S) (e : Edge U) (hedge : e∈D.edges)
    (v : U) (hv : v∈P) (hpair : (e.left=x ∧ e.right=v) ∨ (e.left=v ∧ e.right=x)) :
    v∈live D P x := by
  obtain ⟨t,ht1,ht2⟩ := D.edge_cover e hedge
  have he1 := (D.interval e.left (D.edge_ends e hedge).1 t).mp ht1
  have he2 := (D.interval e.right (D.edge_ends e hedge).2 t).mp ht2
  apply List.mem_filter.mpr
  refine ⟨hv,decide_eq_true ?_⟩
  rcases hpair with h|h
  · rw [h.1] at he1
    rw [h.2] at he2
    omega
  · rw [h.1] at he1
    rw [h.2] at he2
    omega

theorem live_transition {U : Type} (D : Decomp U) (P S : List U) (x y : U)
    (he : ordered D=P++x::y::S) :
    live D (P++[x]) y ⊆ x::live D P x := by
  intro v hv
  have hh := List.mem_filter.mp hv
  have hxy := ordered_pairwise D
  rw [he,List.pairwise_append,List.pairwise_cons] at hxy
  have hfirst : D.first x≤D.first y := hxy.2.1.1 y (by simp)
  rcases List.mem_append.mp hh.1 with hv|hv
  · have hlast : D.first y≤D.last v := of_decide_eq_true hh.2
    exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hv,decide_eq_true (Nat.le_trans hfirst hlast)⟩)
  · have hv' : v=x := by simpa using hv
    subst v
    simp

#print axioms ordered_nodup
#print axioms ordered_pairwise
#print axioms live_bound
#print axioms earlier_neighbor_live
#print axioms live_transition
end Q2IntervalPlan
