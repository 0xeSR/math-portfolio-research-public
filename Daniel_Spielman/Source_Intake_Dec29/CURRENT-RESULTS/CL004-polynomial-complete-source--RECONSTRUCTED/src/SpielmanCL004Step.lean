import SpielmanCL004Normalize
open Finset
open scoped BigOperators RealInnerProductSpace
namespace CL004Recovery
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type*} [Fintype V] [DecidableEq V]

def totalEnergy (G : Conn V d) (u : V→Frame d) (S : Finset (Fin d)) : ℝ :=
  ∑ l∈S,energy G (fun i=>u i l)

def test (u g : V→Frame d) (S : Finset (Fin d)) (a : Fin d) : V→E d :=
  fun i=>project (u i) S (g i a)

lemma tests_mass (G : Conn V d) (u g : V→Frame d) (S : Finset (Fin d)) :
    ∑ a : Fin d,mass G (test u g S a) = (d-S.card:ℕ)*vol G := by
  unfold mass test
  rw [sum_comm]
  simp_rw [← mul_sum,project_frame_mass]
  rw [←sum_mul]
  exact mul_comm _ _

lemma tests_energy (G : Conn V d) (u g : V→Frame d) (S : Finset (Fin d)) :
    ∑ a : Fin d,energy G (test u g S a) ≤
      2*(S.card+1:ℝ)^2*totalEnergy G g univ+8*(S.card:ℝ)*d*totalEnergy G u S := by
  have hh (a : Fin d) (i j : V) := projected_pair_sq (u i) (u j) S (G.R i j)
    (g i a) (g j a) ((g i).orthonormal.norm_eq_one a) ((g j).orthonormal.norm_eq_one a)
  calc
    _ ≤ ∑ a : Fin d,∑ i,∑ j,G.w i j*(2*(S.card+1:ℝ)^2*‖g i a-G.R i j (g j a)‖^2+
        8*(S.card:ℝ)*∑ l∈S,‖u i l-G.R i j (u j l)‖^2) := by
      unfold energy test
      apply sum_le_sum; intro a _
      apply sum_le_sum; intro i _
      apply sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (hh a i j) (G.nonneg i j)
    _ = _ := by
      let A : ℝ := 2*(S.card+1:ℝ)^2
      let B : ℝ := 8*(S.card:ℝ)
      change (∑ a : Fin d,∑ i,∑ j,G.w i j*(A*‖g i a-G.R i j (g j a)‖^2+
        B*∑ l∈S,‖u i l-G.R i j (u j l)‖^2)) = A*totalEnergy G g univ+B*d*totalEnergy G u S
      have hE (a : Fin d) :
          (∑ i,∑ j,G.w i j*(A*‖g i a-G.R i j (g j a)‖^2+
           B*∑ l∈S,‖u i l-G.R i j (u j l)‖^2)) =
          A*energy G (fun i=>g i a)+B*totalEnergy G u S := by
        have hsum : (∑ i,∑ j,∑ l∈S,G.w i j*‖u i l-G.R i j (u j l)‖^2) =
            totalEnergy G u S := by
          unfold totalEnergy energy
          simp_rw [sum_comm (s:=univ) (t:=S)]
        calc
          _ = ∑ i,∑ j,(A*(G.w i j*‖g i a-G.R i j (g j a)‖^2)+
              B*∑ l∈S,G.w i j*‖u i l-G.R i j (u j l)‖^2) := by
            apply sum_congr rfl; intro i _
            apply sum_congr rfl; intro j _
            rw [←mul_sum]; ring
          _ = A*energy G (fun i=>g i a)+B*(∑ i,∑ j,∑ l∈S,G.w i j*‖u i l-G.R i j (u j l)‖^2) := by
            unfold energy
            simp only [sum_add_distrib,←mul_sum]
          _ = _ := by rw [hsum]
      simp_rw [hE,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold totalEnergy
      ring

/-- Exact constrained Rayleigh optimization with nonnegative additive error in quotient.
    Any test orthogonal to all previous unnormalized columns is admissible. -/
def NearMin (G : Conn V d) (x : V→Fin d→E d) (S : Finset (Fin d))
    (j : Fin d) (η : ℝ) : Prop :=
  ∀ y : V→E d, (∀ i l,l∈S→⟪x i l,y i⟫=0) →
    energy G (fun i=>x i j)*mass G y≤vol G*(energy G y+η*mass G y)

lemma step_unnormalized (G : Conn V d) (x : V→Fin d→E d) (u g : V→Frame d)
    (S : Finset (Fin d)) (j : Fin d) (hj:j∉S) (η : ℝ) (hη:0≤η) (hvol:0<vol G)
    (hxu : ∀ i l,x i l=‖x i l‖ • u i l) (hmin:NearMin G x S j η) :
    energy G (fun i=>x i j)≤
      2*(S.card+1:ℝ)^2*totalEnergy G g univ+
        8*(S.card:ℝ)*d*totalEnergy G u S+η*vol G := by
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
    have hs : S ⊂ (univ : Finset (Fin d)) := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, by intro h; apply hj; rw [h]; exact mem_univ j⟩
    simpa using card_lt_card hs
  have h1 : (1:ℝ)≤(d-S.card:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hcard
  have hc : (0:ℝ)<(d-S.card:ℕ) := by linarith
  have hcancel : energy G (fun i=>x i j)*(d-S.card:ℕ) ≤
      (∑ a : Fin d,energy G (test u g S a))+η*((d-S.card:ℕ)*vol G) := by
    apply le_of_mul_le_mul_right _ hvol
    convert hsum using 1 <;> ring
  have hsum0 : 0≤∑ a : Fin d,energy G (test u g S a) := sum_nonneg fun a _=>energy_nonneg G _
  have hnew : energy G (fun i=>x i j)≤(∑ a : Fin d,energy G (test u g S a))+η*vol G := by
    apply le_of_mul_le_mul_right _ hc
    calc
      _ ≤ _ := hcancel
      _ ≤ ((∑ a : Fin d,energy G (test u g S a))+η*vol G)*(d-S.card:ℕ) := by
        nlinarith [mul_nonneg hsum0 (sub_nonneg.mpr h1)]
  exact hnew.trans (add_le_add_left (tests_energy G u g S) _)

theorem sequential_step (G : Conn V d) (x : V→Fin d→E d) (u g : V→Frame d)
    (S : Finset (Fin d)) (j : Fin d) (hj:j∉S) (η γ : ℝ)
    (hη:0≤η) (hγ:0<γ) (hvol:0<vol G) (hp:Poincare G γ)
    (hm:mass G (fun i=>x i j)=vol G)
    (hxu : ∀ i l,x i l=‖x i l‖ • u i l) (hmin:NearMin G x S j η) :
    energy G (fun i=>u i j)≤(3+12/γ)*
      (2*(S.card+1:ℝ)^2*totalEnergy G g univ+
        8*(S.card:ℝ)*d*totalEnergy G u S+η*vol G) := by
  exact (normalization_energy G (fun i=>x i j) (fun i=>u i j) γ hγ hvol hp hm
    (fun i=>(u i).orthonormal.norm_eq_one j) (fun i=>hxu i j)).trans
    (mul_le_mul_of_nonneg_left (step_unnormalized G x u g S j hj η hη hvol hxu hmin) (by positivity))

end
end CL004Recovery
#print axioms CL004Recovery.tests_mass
#print axioms CL004Recovery.tests_energy
#print axioms CL004Recovery.sequential_step
