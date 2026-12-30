module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Vu.PortSupport

@[expose] public section

/-!
Finite weighted-grid projection step for the exact slack-encoding proof.
If a finite lattice subset admits an injective coordinate projection into
a d-dimensional box, its sum of product weights in [0,1] is bounded by the
dth power of the 1D weight sum. No determinant/Jacobian factor is introduced.
Absolute convergence and the one-dimensional Gaussian sum bound are
separate analytic steps.
-/
namespace Vu.StubbornGridProjection
open Finset
open scoped BigOperators
noncomputable section

def project {k d : ℕ} (p : Fin d ↪ Fin k) (x : Fin k → ℤ) :
    Fin d → ℤ := fun j => x (p j)

theorem prod_drop_coordinates {k d : ℕ} (p : Fin d ↪ Fin k)
    (w : ℤ → ℝ) (w0 : ∀ x, 0 ≤ w x) (w1 : ∀ x, w x ≤ 1)
    (x : Fin k → ℤ) :
    (∏ i, w (x i)) ≤ ∏ j, w (project p x j) := by
  classical
  let S : Finset (Fin k) := univ.map p
  have hh : (∏ i ∈ univ \ S, w (x i)) ≤ 1 :=
    prod_le_one₀ (fun i _ => w0 _) (fun i _ => w1 _)
  have hp : 0 ≤ ∏ i ∈ S, w (x i) := prod_nonneg (fun i _ => w0 _)
  calc
    (∏ i, w (x i)) =
        (∏ i ∈ univ \ S, w (x i)) * ∏ i ∈ S, w (x i) :=
      (prod_sdiff (subset_univ S)).symm
    _ ≤ 1 * ∏ i ∈ S, w (x i) := mul_le_mul_of_nonneg_right hh hp
    _ = _ := by simp only [one_mul, S, prod_map, project, Function.Embedding.coeFn_mk]

theorem weighted_grid_bound {k d : ℕ} (p : Fin d ↪ Fin k)
    (w : ℤ → ℝ) (w0 : ∀ x, 0 ≤ w x) (w1 : ∀ x, w x ≤ 1)
    (S : Finset (Fin k → ℤ)) (B : Finset ℤ)
    (hinj : Set.InjOn (project p) (S : Set (Fin k → ℤ)))
    (hB : ∀ x ∈ S, ∀ j, project p x j ∈ B) :
    (∑ x ∈ S, ∏ i, w (x i)) ≤ (∑ a ∈ B, w a) ^ d := by
  classical
  have hsubset : S.image (project p) ⊆ Fintype.piFinset (fun _ : Fin d => B) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr (hB x hx)
  calc
    _ ≤ ∑ x ∈ S, ∏ j, w (project p x j) :=
      sum_le_sum (fun x _ => prod_drop_coordinates p w w0 w1 x)
    _ = ∑ y ∈ S.image (project p), ∏ j, w (y j) := by
      rw [sum_image]
      exact fun x hx y hy hxy => hinj hx hy hxy
    _ ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin d => B), ∏ j, w (y j) :=
      sum_le_sum_of_subset_of_nonneg hsubset (fun y _ _ => prod_nonneg (fun j _ => w0 _))
    _ = _ := by rw [sum_prod_piFinset]; simp

#print axioms prod_drop_coordinates
#print axioms weighted_grid_bound
end
end Vu.StubbornGridProjection
