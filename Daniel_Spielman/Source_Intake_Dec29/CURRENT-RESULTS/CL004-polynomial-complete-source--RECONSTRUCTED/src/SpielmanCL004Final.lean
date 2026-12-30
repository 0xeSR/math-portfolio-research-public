import SpielmanCL004Step
open Finset
open scoped BigOperators RealInnerProductSpace
namespace CL004Recovery
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complete exactly locally orthogonal raw columns, including arbitrary
    zeros, to a full frame. Every nonzero column is normalized in place. -/
lemma complete_local_frame (x : Fin d→E d)
    (ho : ∀ j l,j≠l→⟪x j,x l⟫=0) :
    ∃ u : Frame d, ∀ j,x j=‖x j‖ • u j := by
  classical
  let S : Set (Fin d) := {i | x i≠0}
  let v : Fin d→E d := fun i=>‖x i‖⁻¹ • x i
  have hv : Orthonormal ℝ (S.restrict v) := by
    constructor
    · intro i
      have hn : 0<‖x i.val‖ := norm_pos_iff.mpr i.property
      change ‖‖x i.val‖⁻¹ • x i.val‖=1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
    · intro i j hij
      have h : i.val≠j.val := fun he=>hij (Subtype.ext he)
      change ⟪‖x i.val‖⁻¹ • x i.val,‖x j.val‖⁻¹ • x j.val⟫=0
      rw [real_inner_smul_left,real_inner_smul_right,ho _ _ h,mul_zero,mul_zero]
  obtain ⟨u,hu⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ (E d)=Fintype.card (Fin d) by simp)
  refine ⟨u,?_⟩
  intro j
  by_cases h : x j=0
  · simp [h]
  · rw [hu j h]
    have hn : ‖x j‖≠0 := norm_ne_zero_iff.mpr h
    change _=‖x j‖ • (‖x j‖⁻¹ • x j)
    rw [smul_smul,mul_inv_cancel₀ hn,one_smul]

def priorSet (j : Fin d) : Finset (Fin d) := univ.filter (·<j)

lemma prefix_notMem (j : Fin d) : j∉priorSet j := by simp [priorSet]
lemma prefix_card_lt (j : Fin d) : (priorSet j).card<d := by
  have h : priorSet j ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,by intro h; apply prefix_notMem j; rw [h]; exact mem_univ j⟩
  simpa using card_lt_card h

lemma finite_amplification (f : Fin d→ℝ) (A B : ℝ) (hA:0≤A) (hB:0≤B)
    (h : ∀ j,f j≤A+B*∑ l∈priorSet j,f l) :
    ∑ j,f j≤(d:ℝ)*A*(1+d*B)^d := by
  classical
  let L : ℝ := 1+d*B
  have hL : 1≤L := by dsimp [L]; linarith [mul_nonneg (Nat.cast_nonneg d : (0:ℝ)≤d) hB]
  have hf : ∀ n,∀ j : Fin d, j.val=n→f j≤A*L^n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j hj
      by_cases hn:n=0
      · have hs : priorSet j=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro l hl
          have hl' : l.val<j.val := (mem_filter.mp hl).2
          omega
        simpa [hs,hn] using h j
      · have hsum : ∑ l∈priorSet j,f l≤(d:ℝ)*(A*L^(n-1)) := by
          calc
            _ ≤ ∑ _l∈priorSet j,A*L^(n-1) := by
              apply sum_le_sum
              intro l hl
              have hl' : l.val<n := by simpa [←hj] using (mem_filter.mp hl).2
              exact (ih l.val hl' l rfl).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hL (by omega)) hA)
            _ ≤ _ := by
              simp only [sum_const,nsmul_eq_mul]
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast (prefix_card_lt j).le
        calc
          _ ≤ A+B*(d*(A*L^(n-1))) := (h j).trans (add_le_add_right (mul_le_mul_of_nonneg_left hsum hB) _)
          _ ≤ A*L^(n-1)+B*(d*(A*L^(n-1))) := by
            have hp : 1≤L^(n-1) := one_le_pow₀ hL
            nlinarith [mul_le_mul_of_nonneg_left hp hA]
          _ = _ := by
            rw [show n=n-1+1 by omega,pow_succ]
            dsimp [L]; ring
  calc
    _ ≤ ∑ _j : Fin d,A*L^d := by
      apply sum_le_sum
      intro j _
      exact (hf j.val j rfl).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL j.isLt.le) hA)
    _ = _ := by simp [L]; ring

theorem actual_sequential_amplification (G : Conn V d) (x : V→Fin d→E d) (g : V→Frame d)
    (η γ : ℝ) (hη:0≤η) (hγ:0<γ) (hvol:0<vol G) (hp:Poincare G γ)
    (hm:∀ j,mass G (fun i=>x i j)=vol G)
    (ho:∀ i j l,j≠l→⟪x i j,x i l⟫=0)
    (hmin:∀ j,NearMin G x (priorSet j) j η) :
    ∃ u : V→Frame d,(∀ i j,x i j=‖x i j‖ • u i j) ∧
      totalEnergy G u univ ≤
        d*((3+12/γ)*(2*(d:ℝ)^2*totalEnergy G g univ+η*vol G))*
        (1+d*((3+12/γ)*8*(d:ℝ)^2))^d := by
  classical
  choose u hu using fun i=>complete_local_frame (x i) (ho i)
  refine ⟨u,hu,?_⟩
  let C := 3+12/γ
  let A := C*(2*(d:ℝ)^2*totalEnergy G g univ+η*vol G)
  let B := C*8*(d:ℝ)^2
  have hC : 0≤C := by dsimp [C]; positivity
  have ht (v : V→Frame d) (S : Finset (Fin d)) : 0≤totalEnergy G v S :=
    sum_nonneg fun l _=>energy_nonneg G _
  have hA : 0≤A := by dsimp [A]; exact mul_nonneg hC (add_nonneg (mul_nonneg (by positivity) (ht g univ)) (mul_nonneg hη hvol.le))
  have hB : 0≤B := by dsimp [B]; positivity
  have hs (j : Fin d) : energy G (fun i=>u i j) ≤ A+B*totalEnergy G u (priorSet j) := by
    have hj := prefix_card_lt j
    have hc : ((priorSet j).card+1:ℝ)≤d := by exact_mod_cast hj
    have hc' : ((priorSet j).card:ℝ)≤d := by linarith
    have h := sequential_step G x u g (priorSet j) j (prefix_notMem j) η γ hη hγ hvol hp (hm j) hu (hmin j)
    calc
      _ ≤ _ := h
      _ ≤ C*(2*(d:ℝ)^2*totalEnergy G g univ+8*(d:ℝ)*d*totalEnergy G u (priorSet j)+η*vol G) := by
        apply mul_le_mul_of_nonneg_left _ hC
        have hsq : ((priorSet j).card+1:ℝ)^2 ≤ (d:ℝ)^2 :=
          pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) hc 2
        have hf : 2*((priorSet j).card+1:ℝ)^2*totalEnergy G g univ ≤ 2*(d:ℝ)^2*totalEnergy G g univ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (ht g univ)
        have hr : 8*((priorSet j).card:ℝ)*d*totalEnergy G u (priorSet j) ≤ 8*(d:ℝ)*d*totalEnergy G u (priorSet j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (by positivity)) (by positivity)) (ht u (priorSet j))
        exact add_le_add_left (add_le_add hf hr) _
      _ = _ := by dsimp [A,B]; ring
  exact finite_amplification (fun j=>energy G (fun i=>u i j)) A B hA hB hs

end
end CL004Recovery
#print axioms CL004Recovery.complete_local_frame
#print axioms CL004Recovery.finite_amplification
#print axioms CL004Recovery.actual_sequential_amplification
