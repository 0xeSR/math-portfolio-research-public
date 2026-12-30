module

public import Vu.StubbornVu116Assembly
public import XieInputs435Public

public section

/- The desired single-toolchain endpoint. Do not mark as compiled until actual
olean creation and the axiom report have passed in pinned Lean 4.35.0. -/
namespace Vu.StubbornCompleteModule435
open Filter
open scoped Topology

theorem fully_solved :
    Tendsto Vu.Stubborn.failureProbability atTop (𝓝 0) :=
  Vu.StubbornVu116Assembly.stubborn_whp_of_xie_interfaces
    Vu435Mirror.mirrored_clean_span_input
    Vu435Mirror.mirrored_rect_card_input
    Vu435Mirror.mirrored_structured_residual_card_input

#print axioms fully_solved
end Vu.StubbornCompleteModule435
