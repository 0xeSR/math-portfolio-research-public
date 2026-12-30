import scripts.DefectAlternateNumeratorRemainder
/-! Reparameterization by the genuine maximum entry error converts the
scalar analytic remainder into epsilon times the sum of ten actual
entry squares (the integrated Ward budget). -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectAlternateNumeratorJet
namespace Vu.DefectAlternateNormedJet
theorem rescale (m p θ:ℂ) (v:X):
    num m p θ v=num m p 1 (θ • v) ∧ den m p θ v=den m p 1 (θ • v) ∧ jet m p θ v=jet m p 1 (θ • v):=by
  refine ⟨by simp [num,Pi.smul_apply,smul_eq_mul],by simp [den,Pi.smul_apply,smul_eq_mul];ring,?_⟩
  simp [jet,n1,n2,d1,l,Pi.smul_apply,smul_eq_mul];ring
theorem sq_sup (x:X):‖x‖^2≤∑i,‖x i‖^2:=by
  let S:=∑i,‖x i‖^2;have hS:0≤S:=Finset.sum_nonneg (fun i _=>sq_nonneg ‖x i‖)
  have hh:‖x‖≤Real.sqrt S:=(pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (fun i=>by
    have h₁:‖x i‖^2≤S:=Finset.single_le_sum (fun j _=>sq_nonneg ‖x j‖) (Finset.mem_univ i)
    exact (Real.le_sqrt (norm_nonneg _) hS).mpr (by simpa only [pow_two] using h₁))
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (Real.sq_sqrt hS)
theorem actual:∃K:ℝ,0≤K ∧∀(m p:ℂ)(x:X)(E:ℝ),Vu.DefectActualAlternateNumerator.q m m p=0→
    ‖m‖≤1→‖p‖≤1→‖x‖≤E→E≤1→1/2≤‖den m p 1 x‖→
    ‖num m p 1 x/den m p 1 x-jet m p 1 x‖≤K*E*(∑i,‖x i‖^2):=by
  obtain ⟨K,hK,h⟩:=Vu.DefectAlternateNumeratorRemainder.uniform;refine ⟨K,hK,?_⟩
  intro m p x E hq hm hp hE h1 hd
  let θ:ℂ:=(‖x‖:ℝ);let v:X:=θ⁻¹ • x
  have hθ:‖θ‖=‖x‖:=by simp [θ,Real.norm_eq_abs]
  have hscale:θ • v=x:=by
    by_cases hn:θ=0
    · have hx:‖x‖=0:=by simpa only [hn,norm_zero] using hθ.symm
      have hz:x=0:=norm_eq_zero.mp hx
      simp [v,hz]
    · unfold v;rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
  have hv:‖v‖≤1:=by
    unfold v;rw [norm_smul,norm_inv,hθ];by_cases hh:‖x‖=0
    · simp [hh]
    · rw [inv_mul_cancel₀ hh]
  have hs:=rescale m p θ v;rw [hscale] at hs
  have hw:=h m p θ v hq hm hp (hθ.le.trans (hE.trans h1)) hv (by rw [hs.2.1];exact hd)
  rw [hs.1,hs.2.1,hs.2.2,hθ] at hw
  apply hw.trans
  rw [pow_succ,mul_comm (‖x‖^2) ‖x‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hE (sq_sup x) (sq_nonneg _) ((norm_nonneg x).trans hE)) hK
#print axioms rescale
#print axioms sq_sup
#print axioms actual
end Vu.DefectAlternateNormedJet
