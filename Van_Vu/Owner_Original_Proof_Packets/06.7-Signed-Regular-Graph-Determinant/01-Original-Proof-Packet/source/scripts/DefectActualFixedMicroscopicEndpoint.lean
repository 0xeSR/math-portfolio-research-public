import scripts.DefectActualHHWScalarCap
import scripts.DefectActualPhysicalGraphGap
/-! The actual fixed-microscopic smoothing-to-real endpoint, with both
probability gates discharged from checked source theorems for the finite
uniform graph; no determinant fluctuation claim follows by itself. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Classical BigOperators
open Vu.DefectActualMicroscopicTransfer Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualFixedMicroscopicEndpoint
theorem cap (d:ℕ)(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hlim:Tendsto N atTop atTop)[hh:∀n,Nonempty (RegularGraph (N n) d)]:
 ∀ε>0,∃B>0,∀ᶠ n in atTop,(regularGraphLaw (N n) d).real {g|B < microscopicCap g}<ε:=by
 intro ε he;obtain ⟨B,hB,h⟩:=@Vu.DefectActualHHWScalarCap.actual d hd N hn hlim hh ε he
 exact ⟨B,hB,Eventually.of_forall h⟩
theorem nonsingular (d:ℕ)(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hlim:Tendsto N atTop atTop)[hh:∀n,Nonempty (RegularGraph (N n) d)]:
 Tendsto (fun n=>(regularGraphLaw (N n) d).real {g|detReal g=0}) atTop (𝓝 0):=
 actual_nonsingularity_from_gap N d (@Vu.DefectActualPhysicalGraphGap.actual d hd N hn hlim hh)
theorem micro_to_real (d:ℕ)(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hlim:Tendsto N atTop atTop)[hh:∀n,Nonempty (RegularGraph (N n) d)](Y:ℝ)(hY:0<Y):
 ∀b>0,Tendsto (fun n=>(regularGraphLaw (N n) d).real {g|b< |microError g Y/Real.sqrt (Real.log (N n:ℝ))|}) atTop (𝓝 0):=
 actual_micro_error_vanishes N d Y hd hY hn hlim (@Vu.DefectActualPhysicalGraphGap.actual d hd N hn hlim hh) (cap d hd N hn hlim)
theorem magnitude_reduction (d:ℕ)(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,1<N n)(hlim:Tendsto N atTop atTop)[hh:∀n,Nonempty (RegularGraph (N n) d)](Y:ℝ)(hY:0<Y)
 (L:Vu.DefectOrderedUpperBand.OrderedGraphTransport N d 401)
 (hmeso:∀b>0,Tendsto (fun n=>(regularGraphLaw (N n) d).real {g|b< |microscopicCenteredNormalized (N n) d Y g-smoothNormalized (N n) d 401 g|}) atTop (𝓝 0)):
 Tendsto (fun n=>realLaw (N n) d) atTop (𝓝 Vu.DefectLevyBridge.standardNormal) ∧
 Tendsto (fun n=>(regularGraphLaw (N n) d).real {g|detReal g=0}) atTop (𝓝 0):=
 actual_magnitude_limit_from_ordered_graph_inputs N d 401 Y hd hY hn hlim L
 (@Vu.DefectActualPhysicalGraphGap.actual d hd N (fun n=>by have h:=hn n;omega) hlim hh) (cap d hd N (fun n=>by have h:=hn n;omega) hlim) hmeso
#print axioms cap
#print axioms nonsingular
#print axioms micro_to_real
#print axioms magnitude_reduction
end Vu.DefectActualFixedMicroscopicEndpoint
