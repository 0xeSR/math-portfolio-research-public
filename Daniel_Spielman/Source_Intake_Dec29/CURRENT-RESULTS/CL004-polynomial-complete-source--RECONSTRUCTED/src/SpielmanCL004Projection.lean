import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic
open Finset
open scoped BigOperators RealInnerProductSpace
namespace CL004Recovery
noncomputable section
set_option maxHeartbeats 1000000
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Frame (d : ℕ) := OrthonormalBasis (Fin d) ℝ (E d)

def project (u : Frame d) (S : Finset (Fin d)) (x : E d) : E d :=
  x - ∑ l∈S, ⟪u l,x⟫ • u l

lemma project_inner_zero (u : Frame d) (S : Finset (Fin d)) (x : E d) (l : Fin d) (hl:l∈S) :
    ⟪u l,project u S x⟫ = 0 := by
  unfold project
  rw [inner_sub_right,u.orthonormal.inner_right_sum _ hl,sub_self]

lemma project_complement (u : Frame d) (S : Finset (Fin d)) (x : E d) :
    project u S x=∑ l∈Sᶜ, ⟪u l,x⟫ • u l := by
  classical
  have h := sum_compl_add_sum S (fun l=>⟪u l,x⟫ • u l)
  have hr : (∑ l : Fin d,⟪u l,x⟫ • u l)=x := by simpa [u.repr_apply_apply] using u.sum_repr x
  unfold project
  rw [hr] at h
  exact sub_eq_iff_eq_add.mpr h.symm

lemma project_norm_sq (u : Frame d) (S : Finset (Fin d)) (x : E d) :
    ‖project u S x‖^2=∑ l∈Sᶜ, ⟪u l,x⟫^2 := by
  classical
  rw [project_complement,← real_inner_self_eq_norm_sq, sum_inner]
  apply sum_congr rfl
  intro l hl
  rw [real_inner_smul_left,u.orthonormal.inner_right_sum _ hl,pow_two]

lemma project_frame_mass (u g : Frame d) (S : Finset (Fin d)) :
    ∑ a : Fin d, ‖project u S (g a)‖^2 = (d-S.card:ℕ) := by
  classical
  simp_rw [project_norm_sq]
  rw [sum_comm]
  calc
    _ = ∑ l∈Sᶜ, ‖u l‖^2 := by
      apply sum_congr rfl
      intro l hl
      rw [← g.sum_sq_inner_right (u l)]
      apply sum_congr rfl
      intro a ha
      rw [real_inner_comm]
    _ = _ := by simp [u.orthonormal.norm_eq_one,card_compl]

lemma norm_rank_diff (u v x y : E d) (hu:‖u‖=1) (hv:‖v‖=1)
    (hx:‖x‖=1) (hy:‖y‖=1) :
    ‖⟪u,x⟫ • u-⟪v,y⟫ • v‖ ≤ ‖x-y‖+2*‖u-v‖ := by
  have he : ⟪u,x⟫ • u-⟪v,y⟫ • v =
      ⟪u,x⟫ • (u-v)+(⟪u,x⟫-⟪v,y⟫) • v := by
    rw [smul_sub,sub_smul]; abel
  have h₁ : |⟪u,x⟫|≤1 := by simpa [hu,hx] using abs_real_inner_le_norm u x
  have h₂ : |⟪u,x⟫-⟪v,y⟫|≤‖x-y‖+‖u-v‖ := by
    have h : ⟪u,x⟫-⟪v,y⟫=⟪u,x-y⟫+⟪u-v,y⟫ := by rw [inner_sub_right,inner_sub_left]; ring
    rw [h]
    exact (abs_add_le _ _).trans
      (add_le_add (by simpa [hu] using abs_real_inner_le_norm u (x-y))
        (by simpa [hy] using abs_real_inner_le_norm (u-v) y))
  rw [he]
  calc
    _ ≤ ‖⟪u,x⟫ • (u-v)‖+‖(⟪u,x⟫-⟪v,y⟫) • v‖ := norm_add_le _ _
    _ ≤ 1*‖u-v‖+(‖x-y‖+‖u-v‖)*1 := by
      simp only [norm_smul,Real.norm_eq_abs,hv]
      exact add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right h₂ zero_le_one)
    _ = _ := by ring

lemma projected_pair_norm (u v : Frame d) (S : Finset (Fin d))
    (R : E d ≃ₗᵢ[ℝ] E d) (x y : E d) (hx:‖x‖=1) (hy:‖y‖=1) :
    ‖project u S x-R (project v S y)‖ ≤
      (S.card+1:ℝ)*‖x-R y‖+2*∑ l∈S,‖u l-R (v l)‖ := by
  classical
  unfold project
  simp only [map_sub,map_sum,map_smul]
  have he : x-∑ l∈S, ⟪u l,x⟫ • u l-(R y-∑ l∈S,⟪v l,y⟫ • R (v l)) =
      (x-R y)-∑ l∈S, (⟪u l,x⟫ • u l-⟪v l,y⟫ • R (v l)) := by
    rw [sum_sub_distrib]; abel
  rw [he]
  calc
    _ ≤ ‖x-R y‖+‖∑ l∈S, (⟪u l,x⟫ • u l-⟪v l,y⟫ • R (v l))‖ := norm_sub_le _ _
    _ ≤ ‖x-R y‖+∑ l∈S, ‖⟪u l,x⟫ • u l-⟪v l,y⟫ • R (v l)‖ :=
      add_le_add_right (norm_sum_le _ _) _
    _ ≤ ‖x-R y‖+∑ l∈S, (‖x-R y‖+2*‖u l-R (v l)‖) := by
      apply add_le_add_right
      apply sum_le_sum
      intro l hl
      have hh := norm_rank_diff (u l) (R (v l)) x (R y)
        (u.orthonormal.norm_eq_one l) (by simp [v.orthonormal.norm_eq_one l]) hx (by simpa using hy)
      simpa using hh
    _ = _ := by rw [sum_add_distrib,←mul_sum]; simp; ring

lemma projected_pair_sq (u v : Frame d) (S : Finset (Fin d))
    (R : E d ≃ₗᵢ[ℝ] E d) (x y : E d) (hx:‖x‖=1) (hy:‖y‖=1) :
    ‖project u S x-R (project v S y)‖^2 ≤
      2*(S.card+1:ℝ)^2*‖x-R y‖^2+8*(S.card:ℝ)*∑ l∈S,‖u l-R (v l)‖^2 := by
  have hh := projected_pair_norm u v S R x y hx hy
  have hsum : (∑ l∈S, ‖u l-R (v l)‖)^2≤(S.card:ℝ)*∑ l∈S,‖u l-R (v l)‖^2 :=
    sq_sum_le_card_mul_sum_sq
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
  calc
    _ ≤ ((S.card+1:ℝ)*‖x-R y‖+2*∑ l∈S,‖u l-R (v l)‖)^2 := hsq
    _ ≤ 2*((S.card+1:ℝ)*‖x-R y‖)^2+8*(∑ l∈S,‖u l-R (v l)‖)^2 := by nlinarith [sq_nonneg ((S.card+1:ℝ)*‖x-R y‖-2*∑ l∈S,‖u l-R (v l)‖)]
    _ ≤ _ := by rw [mul_pow]; nlinarith [hsum]

end
end CL004Recovery
#print axioms CL004Recovery.project_inner_zero
#print axioms CL004Recovery.project_frame_mass
#print axioms CL004Recovery.projected_pair_sq
