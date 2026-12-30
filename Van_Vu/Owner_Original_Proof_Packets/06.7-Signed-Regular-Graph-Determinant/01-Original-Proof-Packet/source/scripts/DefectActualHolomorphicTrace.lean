import scripts.DefectActualCovarianceTraces
import Mathlib.Analysis.Complex.Liouville
/-! The nonconjugated switch covariance carries the actual trace K².
This makes its uniform derivative control a direct half-disk Cauchy
bound on the same graph resolvent, not an assumed second-moment estimate. -/
noncomputable section
open Matrix Filter Set Metric
open scoped BigOperators Classical
open Vu.DefectActualWeightedCross Vu.DefectActualConditionalSwitchDrift
  Vu.DefectActualCovarianceTraces Vu.DefectActualSimpleSwitchRatio
  Vu.DefectActualSpectralLog Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualHolomorphicTrace
variable {N d : ℕ} (g : RegularGraph N d)
def m (z : ℂ) : ℂ:=(∑ i,((actualEigenvalue g i:ℂ)-z)⁻¹)/(N:ℂ)
def dm (z : ℂ) : ℂ:=(∑ i,((actualEigenvalue g i:ℂ)-z)⁻¹^2)/(N:ℂ)

theorem hasDerivAt_m (z : ℂ) (hz : 0<z.im) : HasDerivAt (m g) (dm g z) z := by
  have hf (i : Fin N) : HasDerivAt (fun w:ℂ=>((actualEigenvalue g i:ℂ)-w)⁻¹)
      (((actualEigenvalue g i:ℂ)-z)⁻¹^2) z := by
    have hn : (actualEigenvalue g i:ℂ)-z≠0 := by
      intro hh
      have hi:=congrArg Complex.im hh
      simp at hi
      linarith
    have hs:=((hasDerivAt_const z (actualEigenvalue g i:ℂ)).sub (hasDerivAt_id z)).inv hn
    simpa only [id_eq,zero_sub,neg_neg,one_div,inv_pow] using hs
  exact (HasDerivAt.sum (fun i _=>hf i)).div_const _

theorem trace_square (η : ℝ) (hη : 0<η) :
    (resolvent g η*resolvent g η).trace/(N:ℂ)=dm g (Z η) := by
  let HA:=shifted_adjacency_hermitian g
  let U : Matrix (Fin N) (Fin N) ℂ:=HA.eigenvectorUnitary
  let f:=fun i=>((actualEigenvalue g i:ℂ)-Z η)⁻¹
  let D:=Matrix.diagonal f
  have hU : star U*U=1 := unitary.coe_star_mul_self HA.eigenvectorUnitary
  have hD : resolvent g η=U*D*star U := shifted_inverse_diagonalization _ HA η hη
  have hK : resolvent g η*resolvent g η=U*(D*D)*star U := by
    rw [hD]
    calc
      _=U*D*(star U*U)*D*star U := by noncomm_ring
      _=_ := by rw [hU,Matrix.mul_one];noncomm_ring
  rw [hK,Matrix.trace_mul_cycle,hU,Matrix.one_mul]
  unfold D
  rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp [dm,f,pow_two]

theorem half_disk (η : ℝ) (hη : 0<η) :
    closedBall (Z η) (η/2) ⊆ {z:ℂ|0<z.im} := by
  intro w hw
  have h:=Complex.abs_im_le_norm (w-Z η)
  rw [mem_closedBall,dist_eq_norm] at hw
  have hi : (Z η).im=η := by simp [Z,Complex.mul_im]
  rw [Complex.sub_im,hi] at h
  change 0<w.im
  have hb:=neg_le_of_abs_le (h.trans hw)
  linarith

/-- For any specified deterministic analytic reference m0, a uniform
entrywise/trace local-law error on the upper circle controls the actual
nonconjugated correction at the center with the sharp 2/eta factor. -/
theorem actual_half_disk_trace (η E : ℝ) (hη : 0<η) (m0 : ℂ→ℂ)
    (h0 : DifferentiableOn ℂ m0 {z:ℂ|0<z.im})
    (he : ∀ z∈sphere (Z η) (η/2),‖m g z-m0 z‖ ≤ E) :
    ‖(resolvent g η*resolvent g η).trace/(N:ℂ)-deriv m0 (Z η)‖ ≤ 2*E/η := by
  have hm : DifferentiableOn ℂ (m g) {z:ℂ|0<z.im} := fun z hz=>
    (hasDerivAt_m g z hz).differentiableAt.differentiableWithinAt
  have ho : IsOpen {z:ℂ|0<z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmem : Z η∈{z:ℂ|0<z.im} := by simpa [Z,Complex.mul_im] using hη
  have hh:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (show 0<η/2 by positivity)
    (((hm.sub h0).diffContOnCl_ball (half_disk η hη))) he
  rw [trace_square g η hη]
  have hD:HasDerivAt (fun z=>m g z-m0 z) (dm g (Z η)-deriv m0 (Z η)) (Z η) :=
    (hasDerivAt_m g (Z η) hmem).sub ((h0.differentiableAt (ho.mem_nhds hmem)).hasDerivAt)
  rw [hD.deriv] at hh
  exact hh.trans_eq (by ring)

#print axioms hasDerivAt_m
#print axioms trace_square
#print axioms actual_half_disk_trace
end Vu.DefectActualHolomorphicTrace
