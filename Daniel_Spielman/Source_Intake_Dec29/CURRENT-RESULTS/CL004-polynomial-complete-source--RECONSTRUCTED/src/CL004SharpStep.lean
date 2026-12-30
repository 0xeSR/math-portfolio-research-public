import CL004Frobenius
open Finset
open scoped BigOperators RealInnerProductSpace
namespace CL004Recovery
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma tests_energy_sharp (G : Conn V d) (u g : V→Frame d) (S : Finset (Fin d)) :
    ∑ a : Fin d,energy G (test u g S a) ≤
      2*totalEnergy G g univ+8*totalEnergy G u S := by
  have hleft : (∑ a : Fin d,energy G (test u g S a)) =
      ∑ i,∑ j,G.w i j*(∑ a : Fin d,‖project (u i) S (g i a)-G.R i j (project (u j) S (g j a))‖^2) := by
    unfold energy test
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp_rw [mul_sum]
  rw [hleft]
  calc
    _ ≤ ∑ i,∑ j,G.w i j*(2*∑ a : Fin d,‖g i a-G.R i j (g j a)‖^2+
        8*∑ l∈S,‖u i l-G.R i j (u j l)‖^2) := by
      apply sum_le_sum; intro i _
      apply sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (projected_frames (u i) (u j) (g i) (g j) (G.R i j) S) (G.nonneg i j)
    _ = _ := by
      have hsum (v : V→Frame d) (T : Finset (Fin d)) :
          totalEnergy G v T = ∑ i, ∑ j, G.w i j * (∑ a∈T,‖v i a-G.R i j (v j a)‖^2) := by
        unfold totalEnergy energy
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
      rw [hsum g univ,hsum u S]
      simp_rw [mul_add, mul_left_comm (G.w _ _) (2:ℝ), mul_left_comm (G.w _ _) (8:ℝ),sum_add_distrib,←mul_sum]

lemma step_mass_sharp (G : Conn V d) (x : V→Fin d→E d) (u g : V→Frame d)
    (S : Finset (Fin d)) (j : Fin d) (hj:j∉S) (η : ℝ) (hvol:0<vol G)
    (hxu : ∀ i l,x i l=‖x i l‖ • u i l) (hmin:NearMin G x S j η) :
    energy G (fun i=>x i j)≤
      (2*totalEnergy G g univ+8*totalEnergy G u S)/((d-S.card:ℕ):ℝ)+η*vol G := by
  have ht (a : Fin d) : energy G (fun i=>x i j)*mass G (test u g S a)≤
      vol G*(energy G (test u g S a)+η*mass G (test u g S a)) := by
    apply hmin
    intro i l hl
    rw [hxu i l,real_inner_smul_left]
    simp [test,project_inner_zero (u i) S (g i a) l hl]
  have hsum := sum_le_sum (s:=(univ : Finset (Fin d))) (fun a _=>ht a)
  simp_rw [←mul_sum,sum_add_distrib] at hsum
  have hms : (∑ a : Fin d,η*mass G (test u g S a))=η*((d-S.card:ℕ)*vol G) := by rw [←mul_sum,tests_mass]
  rw [tests_mass G u g S,hms] at hsum
  have hcard : S.card<d := by
    have hs : S ⊂ (univ : Finset (Fin d)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, by intro h; apply hj; rw [h]; exact mem_univ j⟩
    simpa using card_lt_card hs
  have hc : (0:ℝ)<(d-S.card:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hcard
  have hcancel : energy G (fun i=>x i j)*(d-S.card:ℕ) ≤
      (∑ a : Fin d,energy G (test u g S a))+η*((d-S.card:ℕ)*vol G) := by
    apply le_of_mul_le_mul_right _ hvol
    convert hsum using 1 <;> ring
  rw [show (2*totalEnergy G g univ+8*totalEnergy G u S)/↑(d-S.card)+η*vol G =
    (2*totalEnergy G g univ+8*totalEnergy G u S+η*(↑(d-S.card)*vol G))/↑(d-S.card) by field_simp <;> ring]
  exact (le_div_iff₀ hc).mpr (hcancel.trans (add_le_add_left (tests_energy_sharp G u g S) _))

theorem sharp_step (G : Conn V d) (x : V→Fin d→E d) (u g : V→Frame d)
    (S : Finset (Fin d)) (j : Fin d) (hj:j∉S) (η γ : ℝ)
    (hγ:0<γ) (hvol:0<vol G) (hp:Poincare G γ)
    (hm:mass G (fun i=>x i j)=vol G)
    (hxu : ∀ i l,x i l=‖x i l‖ • u i l) (hmin:NearMin G x S j η) :
    energy G (fun i=>u i j)≤(3+12/γ)*
      ((2*totalEnergy G g univ+8*totalEnergy G u S)/↑(d-S.card)+η*vol G) := by
  exact (normalization_energy G (fun i=>x i j) (fun i=>u i j) γ hγ hvol hp hm
    (fun i=>(u i).orthonormal.norm_eq_one j) (fun i=>hxu i j)).trans
    (mul_le_mul_of_nonneg_left (step_mass_sharp G x u g S j hj η hvol hxu hmin) (by positivity))

#print axioms tests_energy_sharp
#print axioms sharp_step
end
end CL004Recovery
