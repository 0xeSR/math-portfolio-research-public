import R200LiteralBudget
open Lean.Grind GilbertDemand R200Edges R200Cardinality R200Literal
set_option linter.unusedSectionVars false
namespace R200Principal
variable {N M P:Nat}(G:DAG N M P)
theorem walk_reverse {u v:V N M P}{L:List (E M P)}(p:Walk G u v L):
    Walk G v u L.reverse := by
  induction p with
  | nil v=>exact .nil v
  | edge e he=>simpa using (Walk.edge (G:=G) e he.symm)
  | cat p q hp hq=>rw [List.reverse_append];exact .cat hq hp

section Field
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast

theorem walkCost_reverse (w:E M P→K)(L:List (E M P)):
    walkCost w L.reverse=walkCost w L := by
  induction L with
  | nil=>rfl
  | cons e L ih=>
    rw [List.reverse_cons,walkCost_append,ih]
    simp [walkCost];grind

theorem undirected_consistency (w:E M P→K)(h:consistent G w)(e:E M P)
    (u v:V N M P)(he:ends G e=(u,v)∨ends G e=(v,u))
    (L:List (E M P))(p:Walk G u v L):w e≤walkCost w L := by
  rcases he with he|he
  · apply h e L
    simpa [he] using p
  · have hr:=walk_reverse G p
    have hh:=h e L.reverse (by simpa [he] using hr)
    rwa [walkCost_reverse] at hh

/-- Full literal principal: graph has exact cardinalities and edge-simple
construction; arbitrary edge-weight repairs, increase-only repairs, and
directed multicut have identical feasible budgets. Every shorter walk has
positive deficit one. -/
theorem manuscript_full (k:Nat):
    (vertices N M P).Nodup ∧ (vertices N M P).length=N+(M+1)*P ∧
    (edges M P).Nodup ∧ (edges M P).length=M+2*(M+1)*P ∧
    (∀e:E M P,(ends G e).1≠(ends G e).2 ∧ 0<weight G e) ∧
    (∀e f:E M P,ends G e=ends G f∨ends G e=((ends G f).2,(ends G f).1)→e=f) ∧
    ((∃F:List (Fin M),F.Nodup∧multicut G F∧F.length≤k)↔
       (∃w:E M P→K,valid G k w)) ∧
    ((∃F:List (Fin M),F.Nodup∧multicut G F∧F.length≤k)↔
       (∃w:E M P→K,valid G k w∧∀e,(weight G e:K)≤w e)) ∧
    (∀e L,Walk G (ends G e).1 (ends G e).2 L→costNat G L<weight G e→weight G e-costNat G L=1) :=
  ⟨vertices_nodup N M P,vertex_card N M P,edges_nodup M P,edge_card M P,
    fun e=>⟨ends_ne G e,weight_pos G e⟩,ends_simple G,reduction_literal G k,
    reduction_literal_IOMR G k,all_deficits_one G⟩

end Field
#print axioms manuscript_full
#print axioms undirected_consistency
end R200Principal
