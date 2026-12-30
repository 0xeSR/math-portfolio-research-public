import R198BitOps
import R198NumericEnvelope
import R198Polynomial
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198BinaryRefinement
open Lean.Grind R198Binary R198BitOps R198NumericEnvelope R198Polynomial R198GraphMeter GilbertDPWork
open GilbertQ3 GilbertDPSize
variable {V : Type} [DecidableEq V]
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

structure Invocation where
  op : Op
  a : Nat
  b : Nat

def Invocation.cost (k : Nat) (z : Invocation) : Nat :=
  (run z.op (encode z.a k) (encode z.b k)).2

def traceCost (k : Nat) (L : List Invocation) : Nat := (L.map (Invocation.cost k)).sum

theorem trace_correct (k : Nat) (L : List Invocation) (h : ∀ z∈L,z.a<2^k∧z.b<2^k) :
    ∀ z∈L,value (run z.op (encode z.a k) (encode z.b k)).1=meaning z.op z.a z.b := by
  intro z hz
  have hh:=h z hz
  exact (encoded_primitive z.op z.a z.b k hh.1 hh.2).1

theorem trace_bit_bound (k : Nat) (L : List Invocation) (h : ∀ z∈L,z.a<2^k∧z.b<2^k) :
    traceCost k L≤L.length*(16*k+6) := by
  unfold traceCost
  have hb:=sum_le_length_mul (L.map (Invocation.cost k)) (16*k+6) (by
    intro n hn
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hn
    have hh:=h z hz
    exact (encoded_primitive z.op z.a z.b k hh.1 hh.2).2)
  rw [List.length_map] at hb
  exact hb

theorem graph_width_capacity (B b : Nat) (p : Plan) (C n : Nat)
    (hp : GilbertIntervalConnection.leaves p≤6*b) (hc : C≤6*b)
    (hw : AllWeightsLe (2^B) p) (hn : n≤2*numericEnvelope B p C) :
    n<2^(B+12*b+3) := by
  have h:=envelope_bits B p C n hw hn
  have hk : wordWidth B p C≤B+12*b+3 := by unfold wordWidth;omega
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hk)

theorem graph_refinement_bit_bound (_field : K) (L : List (List V)) (adj : V→V→Bool)
    (w : V→V→Nat) (io : Bool) (hSize : ∀ B∈L,B.length≤3)
    (B α : Nat) (calls : List Invocation)
    (hCount : calls.length≤α*(meterRepairBags L adj w io).2)
    (hWidth : ∀ z∈calls,z.a<2^(B+12*L.length+3) ∧ z.b<2^(B+12*L.length+3)) :
    traceCost (B+12*L.length+3) calls≤
      α*graphUpper L.length (6*L.length) (6*L.length)*(16*(B+12*L.length+3)+6) := by
  have hP:=graph_direct_polynomial (0:K) L adj w io hSize
  have hN:=Nat.le_trans hCount (Nat.mul_le_mul_left α hP)
  exact Nat.le_trans (trace_bit_bound _ _ hWidth) (Nat.mul_le_mul_right _ hN)

#print axioms trace_correct
#print axioms trace_bit_bound
#print axioms graph_width_capacity
#print axioms graph_refinement_bit_bound
end R198BinaryRefinement

