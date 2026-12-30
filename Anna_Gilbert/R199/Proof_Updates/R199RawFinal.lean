import R199Padding
import R199ActualField
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace R199RawFinal
open Lean.Grind GilbertCliqueCut R199GraphSemantics R199ActualField R199Padding R199Size R199Physical R199Repaired
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast

theorem raw_final_reduction (B : RawInput)
    (h : ∀ p, p.1 < p.2 → B.edges p ≠ []) :
    let I := B.padded h
    (B.Clique ↔ ∃ F : List (E I), Cut F) ∧
    (B.Clique ↔ ∃ (F : List (RE I)) (w : RE I → K), ExactGraphRepair fieldScalar F w) ∧
    (B.Clique ↔ ∃ (F : List (RE I)) (w : RE I → Nat),
      ExactGraphIO (fieldScalar (K:=K)) F (fun e => (w e:K))) ∧
    I.K=(B.k*B.k-B.k)*(B.k+1)+B.k ∧
    I.m=B.width := by
  let I := B.padded h
  have hr := raw_padded_iff B h
  have hf := actual_field_graph_reduction (K:=K) I
  exact ⟨hr.trans hf.1,hr.trans hf.2.1,hr.trans hf.2.2,budget_polynomial I,rfl⟩

def boundG (I : Inst) : Nat := I.k*I.k*(I.k+1)
def boundH (I : Inst) : Nat := boundG I*(4*I.m+3)

theorem gads_bound (I : Inst) : (allGads I).length ≤ boundG I := by
  have hp := color_pair_count I
  have hl : (allPairs I).length ≤ I.k*I.k := by omega
  rw [gadget_count]
  exact Nat.mul_le_mul_right _ hl

theorem hard_gads_bound (I : Inst) : (allHard I).length≤boundH I := by
  rw [hard_count]
  exact Nat.mul_le_mul_right _ (gads_bound I)

theorem polynomial_bounds (I : Inst) :
    (allREdges I).length≤
      boundG I*(2*I.m+1)+I.u+boundH I*((I.K+1)*I.A)+3*(I.K+1) ∧
    (allRVertices I).length≤
      2+I.u+boundG I*(2*I.m+2)+boundH I*((I.K+1)*I.A)+2*(I.K+1) := by
  have he := repaired_edge_bound I
  have hv := repaired_vertex_bound I
  have hg1 := Nat.mul_le_mul_right (2*I.m+1) (gads_bound I)
  have hg2 := Nat.mul_le_mul_right (2*I.m+2) (gads_bound I)
  have hh := Nat.mul_le_mul_right ((I.K+1)*I.A) (hard_gads_bound I)
  exact ⟨by omega,by omega⟩

theorem raw_final_with_size (B : RawInput)
    (h : ∀ p, p.1 < p.2 → B.edges p ≠ []) :
    let I := B.padded h
    (B.Clique ↔ ∃ (F : List (RE I)) (w : RE I → K), ExactGraphRepair fieldScalar F w) ∧
    (B.Clique ↔ ∃ (F : List (RE I)) (w : RE I → Nat), ExactGraphIO (fieldScalar (K:=K)) F (fun e => (w e:K))) ∧
    I.K=(B.k*B.k-B.k)*(B.k+1)+B.k ∧ I.m=B.width ∧
    (allREdges I).length≤
      boundG I*(2*I.m+1)+I.u+boundH I*((I.K+1)*I.A)+3*(I.K+1) ∧
    (allRVertices I).length≤
      2+I.u+boundG I*(2*I.m+2)+boundH I*((I.K+1)*I.A)+2*(I.K+1) := by
  have hF := raw_final_reduction (K:=K) B h
  have hS := polynomial_bounds (B.padded h)
  exact ⟨hF.2.1,hF.2.2.1,hF.2.2.2.1,hF.2.2.2.2,hS.1,hS.2⟩

#print axioms raw_final_reduction
#print axioms gads_bound
#print axioms hard_gads_bound
#print axioms polynomial_bounds
#print axioms raw_final_with_size
end
end R199RawFinal
