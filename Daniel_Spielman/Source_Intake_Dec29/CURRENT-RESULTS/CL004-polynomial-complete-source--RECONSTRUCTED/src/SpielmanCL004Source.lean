import SpielmanCL004Final
open Finset
open scoped BigOperators RealInnerProductSpace
namespace CL004Recovery
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The actual ordered prefix constraints imply pairwise local orthogonality. -/
lemma prefix_orthogonality (x:V→Fin d→E d) (h:∀ i j l,l<j→⟪x i l,x i j⟫=0) :
    ∀ i j l,j≠l→⟪x i j,x i l⟫=0 := by
  intro i j l hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact h i l j hlt
  · rw [real_inner_comm]
    exact h i j l hgt

/-- The usual additive quotient guarantee implies the archived cross-multiplied
condition, including feasible tests of zero mass. -/
lemma quotient_to_nearMin (G:Conn V d) (x:V→Fin d→E d) (j:Fin d)
    (η:ℝ) (hvol:0<vol G)
    (hopt:∀ y:V→E d,0<mass G y→(∀ i l,l<j→⟪x i l,y i⟫=0)→
      energy G (fun i=>x i j)/vol G≤energy G y/mass G y+η) :
    NearMin G x (priorSet j) j η := by
  intro y hy
  by_cases hp:0<mass G y
  · have hh:=hopt y hp (fun i l hl=>hy i l (by simp [priorSet,hl]))
    have hh':energy G (fun i=>x i j)≤(energy G y/mass G y+η)*vol G:=(div_le_iff₀ hvol).mp hh
    have hm:=mul_le_mul_of_nonneg_right hh' hp.le
    convert hm using 1
    field_simp
    <;> ring
  · have hz:mass G y=0:=le_antisymm (le_of_not_gt hp) (mass_nonneg G y)
    rw [hz,mul_zero,mul_zero,add_zero]
    exact mul_nonneg hvol.le (energy_nonneg G y)

/-- Any scalar Poincaré estimate stated in normalized-Rayleigh form
implies the oriented-energy convention used by the recovery proof. -/
lemma rayleigh_to_poincare (G:Conn V d) (γ:ℝ)
    (h:∀ f:V→ℝ,0<variance G f→γ≤scalarEnergy G f/(2*variance G f)) :
    Poincare G (2*γ) := by
  intro f
  have hv:0≤variance G f:=sum_nonneg fun i _=>mul_nonneg (deg_nonneg G i) (sq_nonneg _)
  by_cases hpos:0<variance G f
  · have hh:γ*(2*variance G f)≤scalarEnergy G f:=(le_div_iff₀ (by positivity)).mp (h f hpos)
    linarith
  · have h0:variance G f=0:=le_antisymm (le_of_not_gt hpos) hv
    rw [h0,mul_zero]
    exact sum_nonneg fun i _=>sum_nonneg fun j _=>mul_nonneg (G.nonneg i j) (sq_nonneg _)

theorem every_normalized_output (G : Conn V d) (x : V→Fin d→E d) (g : V→Frame d)
    (η γ : ℝ) (hη:0≤η) (hγ:0<γ) (hvol:0<vol G) (hp:Poincare G γ)
    (hm:∀ j,mass G (fun i=>x i j)=vol G)
    (ho:∀ i j l,j≠l→⟪x i j,x i l⟫=0)
    (hmin:∀ j,NearMin G x (priorSet j) j η) :
    ∀u : V→Frame d,(∀ i j,x i j=‖x i j‖ • u i j) →
      totalEnergy G u univ ≤
        d*((3+12/γ)*(2*(d:ℝ)^2*totalEnergy G g univ+η*vol G))*
        (1+d*((3+12/γ)*8*(d:ℝ)^2))^d := by
  classical
  intro u hu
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


/-- The full original sequential procedure, with the actual ordered local
constraints and quotient near-minimization hypothesis. Its guarantee holds
for every legal normalized output, including all choices at zero columns. -/
theorem actual_quotient_output (G:Conn V d) (x:V→Fin d→E d) (g:V→Frame d)
    (η γ:ℝ) (hη:0≤η) (hγ:0<γ) (hvol:0<vol G)
    (hgap:∀ f:V→ℝ,0<variance G f→γ≤scalarEnergy G f/(2*variance G f))
    (hm:∀ j,mass G (fun i=>x i j)=vol G)
    (hlocal:∀ i j l,l<j→⟪x i l,x i j⟫=0)
    (hopt:∀ j y,0<mass G y→(∀ i l,l<j→⟪x i l,y i⟫=0)→
       energy G (fun i=>x i j)/vol G≤energy G y/mass G y+η) :
    (∃u:V→Frame d,∀ i j,x i j=‖x i j‖ • u i j) ∧
    ∀u:V→Frame d,(∀ i j,x i j=‖x i j‖ • u i j)→
      totalEnergy G u univ ≤
        d*((3+12/(2*γ))*(2*(d:ℝ)^2*totalEnergy G g univ+η*vol G))*
        (1+d*((3+12/(2*γ))*8*(d:ℝ)^2))^d := by
  have ho:=prefix_orthogonality x hlocal
  refine ⟨?_,?_⟩
  · choose u hu using fun i=>complete_local_frame (x i) (ho i)
    exact ⟨u,hu⟩
  · exact every_normalized_output G x g η (2*γ) hη (by positivity) hvol
      (rayleigh_to_poincare G γ hgap) hm ho (fun j=>quotient_to_nearMin G x j η hvol (hopt j))

end
end CL004Recovery
#print axioms CL004Recovery.quotient_to_nearMin
#print axioms CL004Recovery.rayleigh_to_poincare
#print axioms CL004Recovery.actual_quotient_output
