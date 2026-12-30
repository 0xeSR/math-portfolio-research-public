import R203CardinalityPrincipal
open GilbertQ8 R203Edges R203Cardinality
set_option linter.unusedSectionVars false
namespace R203Layers

noncomputable def layerEdges {n:Nat}(G:Graph n)(hG:connected G)(x:Fin n)(L:List Nat):List (Fin n×Fin n) :=
  L.flatMap (fun r=>boundaryList G (ball G hG x r))

theorem layerEdges_mem {n:Nat}(G:Graph n)(hG:connected G)(x u v:Fin n)(L:List Nat):
    (u,v)∈layerEdges G hG x L ↔ ∃r∈L,(u,v)∈boundaryList G (ball G hG x r) := by
  unfold layerEdges
  exact List.mem_flatMap

theorem layerEdges_nodup {n:Nat}(G:Graph n)(hG:connected G)(x:Fin n)(L:List Nat)(hL:L.Nodup):
    (layerEdges G hG x L).Nodup := by
  induction L with
  | nil=>simp [layerEdges]
  | cons r L ih =>
    have hp:=List.nodup_cons.mp hL
    unfold layerEdges
    simp only [List.flatMap_cons,List.nodup_append]
    refine ⟨boundaryList_nodup G _,ih hp.2,?_⟩
    intro a ha b hb hab
    subst b
    rcases a with ⟨u,v⟩
    obtain ⟨s,hs,hb'⟩:=(layerEdges_mem G hG x u v L).mp hb
    have he:=edge_crosses_unique_ball G hG x u v r s ha hb'
    exact hp.1 (he ▸ hs)

theorem layerEdges_subset {n:Nat}(G:Graph n)(hG:connected G)(x:Fin n)(L:List Nat):
    layerEdges G hG x L ⊆ edgeList G := by
  intro a ha
  rcases a with ⟨u,v⟩
  obtain ⟨r,_,hr⟩:=(layerEdges_mem G hG x u v L).mp ha
  obtain ⟨hadj,hlt,_⟩:=(boundaryList_mem G _ u v).mp hr
  exact (edgeList_mem G u v).mpr ⟨hadj,hlt⟩

theorem actual_layer_cut_sum {n:Nat}(G:Graph n)(hG:connected G)(x:Fin n)(L:List Nat)(hL:L.Nodup):
    (L.map (fun r=>(boundaryList G (ball G hG x r)).length)).sum≤(edgeList G).length := by
  have h: (layerEdges G hG x L).length≤(edgeList G).length:=
    List.Nodup.length_le_of_subset (layerEdges_nodup G hG x L hL) (layerEdges_subset G hG x L)
  unfold layerEdges at h
  rwa [List.length_flatMap] at h

#print axioms actual_layer_cut_sum
end R203Layers
