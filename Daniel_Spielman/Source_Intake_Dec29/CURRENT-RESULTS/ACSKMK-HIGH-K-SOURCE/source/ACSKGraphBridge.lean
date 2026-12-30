import ACSKGraph
import ACSKSource

namespace ACSKGraph
open Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Exact aggregate pair-weight of the explicit original graph.
The actual sampler's Graph stores this weight and the number of copies. -/
def pairWeight (N q k P : ℕ) (hN : q+4*k<N) (M : ℝ) (x y : V N P) : ℝ :=
  ∑ e : E N q k P, if endpoint N q k P hN e = s(x,y) then weight N q k P M e else 0

def pairCount (N q k P : ℕ) (hN : q+4*k<N) (x y : V N P) : ℕ :=
  ∑ e : E N q k P, if endpoint N q k P hN e = s(x,y) then k else 0

def initialGraph (N q k P : ℕ) (hN : q+4*k<N) (M : ℝ) : ACSK.Graph (V N P) :=
  ⟨pairWeight N q k P hN M,pairCount N q k P hN⟩

lemma pairWeight_edge (N q k P : ℕ) (hN : q+4*k<N) (M : ℝ)
    (e : E N q k P) (x y : V N P) (h : endpoint N q k P hN e = s(x,y)) :
    pairWeight N q k P hN M x y = weight N q k P M e := by
  unfold pairWeight
  rw [←h]
  simp only [(endpoint_injective N q k P hN).eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma pairCount_edge (N q k P : ℕ) (hN : q+4*k<N)
    (e : E N q k P) (x y : V N P) (h : endpoint N q k P hN e = s(x,y)) :
    pairCount N q k P hN x y = k := by
  unfold pairCount
  rw [←h]
  simp only [(endpoint_injective N q k P hN).eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma pairWeight_nonedge (N q k P : ℕ) (hN : q+4*k<N) (M : ℝ)
    (x y : V N P) (h : ∀ e : E N q k P, endpoint N q k P hN e ≠ s(x,y)) :
    pairWeight N q k P hN M x y = 0 := by
  simp [pairWeight,h]

lemma pairCount_nonedge (N q k P : ℕ) (hN : q+4*k<N)
    (x y : V N P) (h : ∀ e : E N q k P, endpoint N q k P hN e ≠ s(x,y)) :
    pairCount N q k P hN x y = 0 := by
  simp [pairCount,h]

theorem source_initial_graph_exact (N q k P : ℕ) (hN : q+4*k<N) (M : ℝ)
    (e : E N q k P) (x y : V N P) (h : endpoint N q k P hN e = s(x,y)) :
    (initialGraph N q k P hN M).weight x y = weight N q k P M e ∧
    (initialGraph N q k P hN M).count x y = k := by
  exact ⟨pairWeight_edge N q k P hN M e x y h,pairCount_edge N q k P hN e x y h⟩

theorem source_initial_graph_nonedge (N q k P : ℕ) (hN : q+4*k<N) (M : ℝ)
    (x y : V N P) (h : ∀ e : E N q k P, endpoint N q k P hN e ≠ s(x,y)) :
    (initialGraph N q k P hN M).weight x y = 0 ∧
    (initialGraph N q k P hN M).count x y = 0 := by
  exact ⟨pairWeight_nonedge N q k P hN M x y h,pairCount_nonedge N q k P hN x y h⟩

theorem actual_degree (N q k P : ℕ) (hN : q+4*k<N) (z : V N P) :
    (supportGraph N q k P hN).degree z = incident N q k P hN z := by
  classical
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, incident_card, Fintype.card_subtype]
  have heq : (supportGraph N q k P hN).incidenceFinset z =
      (univ.filter (fun e : E N q k P => z ∈ endpoint N q k P hN e)).image
        (endpoint N q k P hN) := by
    ext e
    simp only [SimpleGraph.mem_incidenceFinset,SimpleGraph.incidenceSet,
      Set.mem_setOf_eq,support_edges,Finset.mem_coe,edges,Finset.mem_image,
      Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨t,rfl⟩,hz⟩
      exact ⟨t,hz,rfl⟩
    · rintro ⟨t,hz,rfl⟩
      exact ⟨⟨t,rfl⟩,hz⟩
  rw [heq,Finset.card_image_of_injective _ (endpoint_injective N q k P hN)]

#print axioms source_initial_graph_exact
#print axioms source_initial_graph_nonedge
#print axioms actual_degree
end
end ACSKGraph
