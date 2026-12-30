import scripts.DefectActualStarRestrictedAdjacency
import scripts.DefectActualReinsertionWard
/-! Identify the actual family adjacency with the selector-bond used by
the Woodbury estimates, not merely an abstract equally sized graph.
A separated marker is injective on all ordered endpoints. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualReinsertionWard Vu.DefectActualStarSurgery Vu.DefectActualStarDegreeBalance
  Vu.DefectActualStarRestrictedAdjacency
namespace Vu.DefectActualStarEdgeMatrix
variable {V:Type*} [Fintype V] [DecidableEq V] {n:ℕ}
local notation "sw" => Vu.DefectActualPairedEntryCap.swap
def markedGraph (f:I n→V):SimpleGraph V:=familyGraph (fun i=>f (i,false)) (fun i=>f (i,true))
omit [Fintype V] [DecidableEq V] in
theorem adjacency (f:I n→V) (hf:Function.Injective f) (x y:V) :
    (markedGraph f).Adj x y ↔ ∃i:I n,x=f i ∧ y=f (sw i):=by
  unfold markedGraph familyGraph;simp only [SimpleGraph.fromEdgeSet_adj,Set.mem_range]
  constructor
  · rintro ⟨⟨k,hh⟩,_⟩
    rcases Sym2.eq_iff.mp hh with hp|hp
    · exact ⟨(k,false),hp.1.symm,hp.2.symm⟩
    · exact ⟨(k,true),hp.2.symm,hp.1.symm⟩
  · rintro ⟨⟨k,i⟩,rfl,rfl⟩
    constructor
    · cases i
      · exact ⟨k,rfl⟩
      · exact ⟨k,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩
    · intro h
      exact (swap_ne (k,i)) (hf h).symm

theorem actual_matrix (f:I n→V) (hf:Function.Injective f):edges f=(markedGraph f).adjMatrix ℂ:=by
  ext x y
  have hx:=through (1:M V) (1:M V) f x y
  simp only [Matrix.one_mul,Matrix.mul_one,Matrix.one_apply] at hx
  rw [hx,SimpleGraph.adjMatrix_apply,adjacency f hf]
  by_cases he:∃i:I n,x=f i
  · obtain ⟨i,rfl⟩:=he
    have hs:(∑k:I n,(if f i=f k then (1:ℂ) else 0)*(if f (sw k)=y then 1 else 0))=
        (if f (sw i)=y then 1 else 0):=by simp only [hf.eq_iff,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [hs]
    by_cases hy:y=f (sw i)
    · rw [if_pos hy.symm,if_pos ⟨i,rfl,hy⟩]
    · rw [if_neg (Ne.symm hy),if_neg];rintro ⟨k,hk,hh⟩;exact hy ((hf hk) ▸ hh)
  · have hn(k:I n):x≠f k:=fun h=>he ⟨k,h⟩
    simp [hn]

variable {N d j:ℕ}
def chartSite (m:Marks N d j) (e:Fin n≃Fin j×Fin d) (p:I n):Fin N:=
  if p.2 then m.a (e p.1).1 (e p.1).2 else m.b (e p.1).1 (e p.1).2
theorem chart_graph (m:Marks N d j) (e:Fin n≃Fin j×Fin d):
    markedGraph (chartSite m e)=remote m:=by
  unfold markedGraph remote familyGraph
  congr 1
  ext z
  constructor
  · rintro ⟨k,rfl⟩;exact ⟨e k,rfl⟩
  · rintro ⟨k,rfl⟩;refine ⟨e.symm k,?_⟩;simp [chartSite]
#print axioms adjacency
#print axioms actual_matrix
#print axioms chart_graph
end Vu.DefectActualStarEdgeMatrix
