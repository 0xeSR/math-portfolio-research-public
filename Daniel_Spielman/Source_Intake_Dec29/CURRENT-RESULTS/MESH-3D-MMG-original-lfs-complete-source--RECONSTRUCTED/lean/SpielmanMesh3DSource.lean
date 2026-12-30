import SpielmanMesh3DWedge
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

noncomputable section
namespace Mesh3DProtection

open InnerProductGeometry
open scoped RealInnerProductSpace

/-- Strict angle test in the actual Euclidean space, so the source's optional
large-angle exemption does not apply to either common edge. -/
theorem actual_acute {s : ℝ} (hs : s=1 ∨ s= -1) :
    angle (point3 0 s 0) (point3 0 s 1) < Real.pi/2 := by
  have hi : ⟪point3 0 s 0,point3 0 s 1⟫=1 := by
    rw [PiLp.inner_apply]
    change (∑ i : Fin 3, point3 0 s 1 i * point3 0 s 0 i)=1
    simpa only [mul_comm] using (acute_directions hs).1
  have h0 : point3 0 s 0 ≠ 0 := by
    intro h
    rw [h,inner_zero_left] at hi
    norm_num at hi
  have h1 : point3 0 s 1 ≠ 0 := by
    intro h
    rw [h,inner_zero_right] at hi
    norm_num at hi
  rw [angle,Real.arccos_lt_pi_div_two,hi]
  positivity

/-- Source centers are inserted and never removed from the output (§2.3).
A larger output point set is allowed. -/
theorem actual_output_lower (m : ℕ) (centers output : Finset V) (radius : V→ℝ)
    (hp : protective (1/(4*2^m:ℝ)) centers radius)
    (hkeep : centers ⊆ output) :
    2^m≤output.card := (dyadic_protection_lower m centers radius hp).trans
      (Finset.card_le_card hkeep)

#print axioms actual_acute
#print axioms actual_output_lower
end Mesh3DProtection
