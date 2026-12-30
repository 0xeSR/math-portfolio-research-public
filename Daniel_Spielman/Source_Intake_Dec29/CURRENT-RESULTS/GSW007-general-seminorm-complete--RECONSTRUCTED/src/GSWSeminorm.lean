import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Seminorm
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Normed.Operator.Basic
open Finset
namespace GSWSeminorm
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def zeroSpace (p : Seminorm ℝ E) : Submodule ℝ E where
  carrier := {x | p x = 0}
  zero_mem' := map_zero p
  add_mem' := by
    intro x y hx hy
    have h := map_add_le_add p x y
    change p x = 0 at hx
    change p y = 0 at hy
    change p (x+y) = 0
    rw [hx,hy,add_zero] at h
    exact le_antisymm h (apply_nonneg p _)
  smul_mem' := by
    intro a x hx
    change p x = 0 at hx
    change p (a • x) = 0
    rw [map_smul_eq_mul,hx,mul_zero]

theorem add_of_zero (p : Seminorm ℝ E) {x y : E} (hx : p x = 0) :
    p (x+y) = p y := by
  have h1 := map_add_le_add p x y
  have h2 := map_add_le_add p (-x) (x+y)
  rw [map_neg_eq_map,hx,zero_add] at h2
  rw [neg_add_cancel_left] at h2
  rw [hx,zero_add] at h1
  exact le_antisymm h1 h2

theorem functional_bound (p : Seminorm ℝ E) (f : E →ₗ[ℝ] ℝ)
    (h : ∀ x, p x = 0 → f x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, |f x| ≤ C * p x := by
  obtain ⟨Q,hQ⟩ := (zeroSpace p).exists_isCompl
  let q : Seminorm ℝ Q := p.comp Q.subtype
  letI : SeminormedAddCommGroup Q := q.toAddGroupSeminorm.toSeminormedAddCommGroup
  have hsep (x : Q) (hx : ‖x‖ = 0) : x = 0 := by
    apply Subtype.ext
    change (x : E) = 0
    have hK : (x : E) ∈ zeroSpace p := hx
    exact Submodule.disjoint_def.mp hQ.disjoint (x : E) hK x.property
  letI : NormedAddCommGroup Q := NormedAddCommGroup.ofSeparation hsep
  letI : NormedSpace ℝ Q := ⟨fun a x => le_of_eq (map_smul_eq_mul q a x)⟩
  let g : Q →ₗ[ℝ] ℝ := f.comp Q.subtype
  obtain ⟨C,hC,hg⟩ := SemilinearMapClass.bound_of_continuous g g.continuous_of_finiteDimensional
  refine ⟨C,hC,fun x => ?_⟩
  let u := (zeroSpace p).linearProjOfIsCompl Q hQ x
  let v := Q.linearProjOfIsCompl (zeroSpace p) hQ.symm x
  have huv : (u : E) + (v : E) = x :=
    Submodule.IsCompl.projection_add_projection_eq_self hQ x
  have hu : p (u : E) = 0 := u.property
  have hf : f (u : E) = 0 := h _ hu
  have hx : f x = g v := by rw [← huv,map_add,hf,zero_add]; rfl
  have hp : p x = q v := by rw [← huv,add_of_zero p hu]; rfl
  rw [hx,hp]
  exact hg v
end
end GSWSeminorm
#print axioms GSWSeminorm.functional_bound
