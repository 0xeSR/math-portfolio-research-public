import CL004Polynomial
import SpielmanCL004Exists
open Finset
open scoped BigOperators RealInnerProductSpace
namespace CL004Recovery
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem every_polynomial_output (G : Conn V d) (x : V→Fin d→E d) (g : V→Frame d)
    (η γ : ℝ) (M : ℕ) (hη:0≤η) (hγ:0<γ) (hvol:0<vol G) (hp:Poincare G γ)
    (hM:8*(3+12/γ)≤M)
    (hm:∀ j,mass G (fun i=>x i j)=vol G)
    (hmin:∀ j,NearMin G x (priorSet j) j η)
    (u : V→Frame d) (hu : ∀ i j,x i j=‖x i j‖ • u i j) :
      totalEnergy G u univ ≤
        ((3+12/γ)*(2*totalEnergy G g univ+η*vol G))*d*((d:ℝ)+1)^M := by
  classical
  let C:=3+12/γ
  let A:=C*(2*totalEnergy G g univ+η*vol G)
  let B:=8*C
  let f:Fin d→ℝ:=fun j=>energy G (fun i=>u i j)
  have hC : 0≤C := by dsimp [C]; positivity
  have hT : 0≤totalEnergy G g univ := sum_nonneg fun l _=>energy_nonneg G _
  have hA : 0≤A := mul_nonneg hC (add_nonneg (mul_nonneg (by norm_num) hT) (mul_nonneg hη hvol.le))
  have hB : 0≤B := by dsimp [B]; positivity
  have hs (j:Fin d) : f j ≤ A+B*prefixSum f j.val/↑(d-j.val) := by
    have hr : (1:ℝ)≤↑(d-j.val) := by exact_mod_cast Nat.sub_pos_of_lt j.isLt
    have hr' : (0:ℝ)<↑(d-j.val) := by linarith
    have hh := sharp_step G x u g (priorSet j) j (prefix_notMem j) η γ hγ hvol hp (hm j) hu (hmin j)
    rw [prefix_card_eq] at hh
    change f j ≤ _ at hh
    have he : totalEnergy G u (priorSet j)=prefixSum f j.val := rfl
    rw [he] at hh
    apply hh.trans
    dsimp [A,B,C]
    have hdiscount : 2*totalEnergy G g univ/↑(d-j.val) ≤ 2*totalEnergy G g univ := by
      apply (div_le_iff₀ hr').mpr
      nlinarith [mul_nonneg hT (sub_nonneg.mpr hr)]
    have he' : (2*totalEnergy G g univ+8*prefixSum f j.val)/↑(d-j.val)+η*vol G ≤
        2*totalEnergy G g univ+η*vol G+8*prefixSum f j.val/↑(d-j.val) := by
      rw [add_div]
      linarith
    calc
      _ ≤ (3+12/γ)*(2*totalEnergy G g univ+η*vol G+8*prefixSum f j.val/↑(d-j.val)) :=
        mul_le_mul_of_nonneg_left he' hC
      _ = _ := by ring
  exact prefix_polynomial f A B M (fun l=>energy_nonneg G _) hA hB hM hs

theorem actual_polynomial_quotient_output (G:Conn V d) (x:V→Fin d→E d) (g:V→Frame d)
    (η γ:ℝ) (M:ℕ) (hη:0≤η) (hγ:0<γ) (hvol:0<vol G)
    (hM:8*(3+12/(2*γ))≤M)
    (hgap:∀ f:V→ℝ,0<variance G f→γ≤scalarEnergy G f/(2*variance G f))
    (hm:∀ j,mass G (fun i=>x i j)=vol G)
    (hlocal:∀ i j l,l<j→⟪x i l,x i j⟫=0)
    (hopt:∀ j y,0<mass G y→(∀ i l,l<j→⟪x i l,y i⟫=0)→
       energy G (fun i=>x i j)/vol G≤energy G y/mass G y+η) :
    (∃u:V→Frame d,∀ i j,x i j=‖x i j‖ • u i j) ∧
    ∀u:V→Frame d,(∀ i j,x i j=‖x i j‖ • u i j)→
      totalEnergy G u univ ≤
        ((3+12/(2*γ))*(2*totalEnergy G g univ+η*vol G))*d*((d:ℝ)+1)^M := by
  have ho:=prefix_orthogonality x hlocal
  refine ⟨?_,?_⟩
  · choose u hu using fun i=>complete_local_frame (x i) (ho i)
    exact ⟨u,hu⟩
  · exact every_polynomial_output G x g η (2*γ) M hη (by positivity) hvol
      (rayleigh_to_poincare G γ hgap) hM hm
      (fun j=>quotient_to_nearMin G x j η hvol (hopt j))

theorem exact_polynomial_trace (G:Conn V d) (g:V→Frame d) (γ:ℝ) (M:ℕ)
    (hdeg:∀ i,0<deg G i) (hvol:0<vol G) (hγ:0<γ)
    (hM:8*(3+12/(2*γ))≤M)
    (hgap:∀ f:V→ℝ,0<variance G f→γ≤scalarEnergy G f/(2*variance G f)) :
    ∃ x:V→Fin d→E d, ExactPrefix G x d ∧
      (∃u:V→Frame d,∀ i j,x i j=‖x i j‖ • u i j) ∧
      ∀u:V→Frame d,(∀ i j,x i j=‖x i j‖ • u i j)→
        totalEnergy G u univ ≤
        ((3+12/(2*γ))*(2*totalEnergy G g univ+0*vol G))*d*((d:ℝ)+1)^M := by
  obtain ⟨x,hx⟩:=exact_trace_exists G hdeg hvol
  refine ⟨x,hx,?_⟩
  apply actual_polynomial_quotient_output G x g 0 γ M le_rfl hγ hvol hM hgap
  · intro j;exact (hx j j.isLt).1
  · intro i j l hl;exact (hx j j.isLt).2.1 i l hl
  · intro j y hy hy'
    simpa only [add_zero] using (hx j j.isLt).2.2 y hy hy'

#print axioms actual_polynomial_quotient_output
#print axioms exact_polynomial_trace
end
end CL004Recovery
