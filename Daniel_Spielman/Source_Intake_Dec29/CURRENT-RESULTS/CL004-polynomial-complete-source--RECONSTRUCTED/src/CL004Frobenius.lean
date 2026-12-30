import SpielmanCL004Final
open Finset
open scoped BigOperators RealInnerProductSpace
namespace CL004Recovery
noncomputable section
set_option maxHeartbeats 1000000

lemma norm_orth_sum (u : Frame d) (S : Finset (Fin d)) (c : Fin d → ℝ) :
    ‖∑ l∈S,c l • u l‖^2 = ∑ l∈S,(c l)^2 := by
  rw [←real_inner_self_eq_norm_sq,sum_inner]
  apply sum_congr rfl
  intro l hl
  rw [real_inner_smul_left,u.orthonormal.inner_right_sum _ hl,pow_two]

lemma projection_contraction (u : Frame d) (S : Finset (Fin d)) (x : E d) :
    ‖project u S x‖^2 ≤ ‖x‖^2 := by
  rw [project_norm_sq,←u.sum_sq_inner_right]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)

lemma projection_linear_sub (u : Frame d) (S : Finset (Fin d)) (x y : E d) :
    project u S (x-y)=project u S x-project u S y := by
  unfold project
  simp only [inner_sub_right,sub_smul,sum_sub_distrib]
  abel

lemma sum_orth_output (u g : Frame d) (S : Finset (Fin d)) (z : Fin d → E d) :
    ∑ a : Fin d, ‖∑ l∈S, ⟪z l,g a⟫ • u l‖^2 = ∑ l∈S,‖z l‖^2 := by
  simp_rw [norm_orth_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  exact g.sum_sq_inner_left (z l)

lemma sum_orth_input (u g : Frame d) (S : Finset (Fin d)) (z : Fin d → E d) :
    ∑ a : Fin d, ‖∑ l∈S, ⟪u l,g a⟫ • z l‖^2 = ∑ l∈S,‖z l‖^2 := by
  classical
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [sum_comm]
  have he (a k : Fin d) :
      (∑ l∈S, ⟪u l,g a⟫ • z l) k = ⟪∑ l∈S, z l k • u l,g a⟫ := by
    rw [sum_inner]
    simp only [real_inner_smul_left]
    let proj : E d →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin d=>ℝ) k
    change proj (∑ l∈S, ⟪u l,g a⟫ • z l) = _
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    change (∑ l∈S, ⟪u l,g a⟫ * z l k) = _
    apply sum_congr rfl
    intro l _
    ring
  simp_rw [he]
  simp_rw [g.sum_sq_inner_left,norm_orth_sum]
  rw [sum_comm]

lemma norm_add_sq_bound (x y : E d) :
    ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  have h:=norm_add_le x y
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

lemma projection_difference_frob (u v g : Frame d) (S : Finset (Fin d)) :
    ∑ a : Fin d,‖project u S (g a)-project v S (g a)‖^2 ≤
      4*∑ l∈S,‖v l-u l‖^2 := by
  classical
  let z : Fin d→E d := fun l=>v l-u l
  let A : Fin d→E d := fun a=>∑ l∈S,⟪v l,g a⟫ • z l
  let B : Fin d→E d := fun a=>∑ l∈S,⟪z l,g a⟫ • u l
  have he (a : Fin d) : project u S (g a)-project v S (g a)=A a+B a := by
    unfold project A B z
    simp only [inner_sub_left,smul_sub,sub_smul,sum_sub_distrib]
    abel
  simp_rw [he]
  calc
    _ ≤ ∑ a : Fin d,(2*‖A a‖^2+2*‖B a‖^2) := sum_le_sum fun a _=>norm_add_sq_bound _ _
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      dsimp [A,B]
      rw [sum_orth_input,sum_orth_output]
      dsimp [z]
      ring

lemma projected_frames (u v g h : Frame d) (R : E d ≃ₗᵢ[ℝ] E d) (S : Finset (Fin d)) :
    ∑ a : Fin d,‖project u S (g a)-R (project v S (h a))‖^2 ≤
      2*(∑ a : Fin d,‖g a-R (h a)‖^2) + 8*(∑ l∈S,‖u l-R (v l)‖^2) := by
  classical
  let v' := v.map R
  let h' := h.map R
  have hr (a : Fin d) : R (project v S (h a))=project v' S (h' a) := by
    unfold project v' h'
    simp [map_sub,map_sum,map_smul]
  have he (a : Fin d) :
      project u S (g a)-R (project v S (h a))=
      project u S (g a-R (h a))+(project u S (h' a)-project v' S (h' a)) := by
    rw [hr,projection_linear_sub]
    change _=(project u S (g a)-project u S (R (h a)))+(project u S (R (h a))-project v' S (R (h a)))
    abel
  simp_rw [he]
  calc
    _ ≤ ∑ a : Fin d,(2*‖project u S (g a-R (h a))‖^2+
        2*‖project u S (h' a)-project v' S (h' a)‖^2) :=
      sum_le_sum fun a _=>norm_add_sq_bound _ _
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum fun a _=>projection_contraction _ _ _
      · have hh := projection_difference_frob u v' h' S
        simp only [v',OrthonormalBasis.map_apply] at hh
        have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)
        simp_rw [norm_sub_rev (R (v _)) (u _)] at hh'
        nlinarith [hh']

#print axioms projection_difference_frob
#print axioms projected_frames
end
end CL004Recovery
