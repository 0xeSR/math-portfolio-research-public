import GilbertSix
import R199GraphSemantics
import GilbertCliqueField
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace R199ActualField
open Lean.Grind GilbertCliqueCut R199Scalar R199GraphSemantics R199Physical R199Repaired R199Size
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast

def fieldScalar : Scalar K where
  nat := fun n => (n:K)
  add := (·+·)
  le := (·≤·)
  cast_add := fun a b => (GilbertSix.cast_add_nat a b).symm
  cast_le := fun a b => ⟨GilbertCliqueField.cast_reflect a b,GilbertSix.cast_mono_nat a b⟩
  add_assoc := Semiring.add_assoc
  add_zero := by
    intro a
    simp [Semiring.natCast_zero,Semiring.add_zero]

theorem field_comm (x y : K) : (fieldScalar (K:=K)).add x y = fieldScalar.add y x := by
  change x+y=y+x
  grind

theorem actual_field_graph_reduction (I : Inst) :
    (I.Clique ↔ ∃ F : List (E I), Cut F) ∧
    (I.Clique ↔ ∃ (F : List (RE I)) (w : RE I → K), ExactGraphRepair fieldScalar F w) ∧
    (I.Clique ↔ ∃ (F : List (RE I)) (w : RE I → Nat),
      ExactGraphIO (fieldScalar (K:=K)) F (fun e => (w e:K))) :=
  full_graph_reduction fieldScalar field_comm I

theorem field_graph_and_size_certificate (I : Inst) :
    (I.Clique ↔ ∃ (F : List (RE I)) (w : RE I → K), ExactGraphRepair fieldScalar F w) ∧
    (I.Clique ↔ ∃ (F : List (RE I)) (w : RE I → Nat),
      ExactGraphIO (fieldScalar (K:=K)) F (fun e => (w e:K))) ∧
    (∀ e : RE I, rvalid e ↔ e ∈ allREdges I) ∧
    (∀ e : RE I, rvalid e → wt e = 2 ∨ wt e = 2*I.ell+5) ∧
    I.K=(I.k*I.k-I.k)*(I.k+1)+I.k ∧
    (allREdges I).length ≤
      (allGads I).length*(2*I.m+1)+I.u+(allHard I).length*((I.K+1)*I.A)+3*(I.K+1) ∧
    (allRVertices I).length ≤
      2+I.u+(allGads I).length*(2*I.m+2)+(allHard I).length*((I.K+1)*I.A)+2*(I.K+1) :=
  ⟨(actual_field_graph_reduction (K:=K) I).2.1,
    (actual_field_graph_reduction (K:=K) I).2.2,
    fun e => (allREdges_mem e).symm,
    actual_two_weights, budget_polynomial I, repaired_edge_bound I, repaired_vertex_bound I⟩

#print axioms fieldScalar
#print axioms actual_field_graph_reduction
#print axioms field_graph_and_size_certificate
end
end R199ActualField
