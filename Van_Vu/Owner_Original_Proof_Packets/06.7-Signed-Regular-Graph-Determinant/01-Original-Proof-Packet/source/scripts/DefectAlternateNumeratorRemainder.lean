import scripts.DefectAlternateNumeratorJet
/-! Uniform cubic error for the nonlinear alternate rational
second jet. All constants are absolute, without dependence on model,
sample size, height, or directional amplitudes on the unit ball. -/
noncomputable section
open Metric Set
open scoped Classical
open Vu.DefectAlternateNumeratorJet
namespace Vu.DefectAlternateNumeratorRemainder
abbrev Dom:=ℂ × ℂ × ℂ × X
def funR (z:Dom):ℂ:=residue z.1 z.2.1 z.2.2.1 z.2.2.2
set_option maxRecDepth 5000 in
set_option maxHeartbeats 700000 in
theorem continuous_res:Continuous funR:=by
  unfold funR residue diff num Vu.DefectAlternateNumeratorPolynomial.numerator Vu.DefectActualAlternateNumerator.q n1 n2 d1 d2 l
  fun_prop
theorem bounded:∃C:ℝ,0≤C ∧ ∀(m p θ:ℂ)(v:X),‖m‖≤1→‖p‖≤1→‖θ‖≤1→‖v‖≤1→‖residue m p θ v‖≤C:=by
  let U:=closedBall (0:ℂ) 1;let W:=closedBall (0:X) 1
  have hU:IsCompact U:=isCompact_closedBall _ _
  have hW:IsCompact W:=isCompact_closedBall _ _
  obtain ⟨C,hC⟩:=(hU.prod (hU.prod (hU.prod hW))).exists_bound_of_continuousOn continuous_res.continuousOn
  refine ⟨max 0 C,le_max_left ..,?_⟩
  intro m p θ v hm hp ht hv
  apply (hC (m,p,θ,v) ⟨?_,?_,?_,?_⟩).trans (le_max_right ..)
  · simpa only [U,mem_closedBall,dist_zero_right] using hm
  · simpa only [U,mem_closedBall,dist_zero_right] using hp
  · simpa only [U,mem_closedBall,dist_zero_right] using ht
  · simpa only [W,mem_closedBall,dist_zero_right] using hv
theorem uniform:∃C:ℝ,0≤C ∧ ∀(m p θ:ℂ)(v:X),Vu.DefectActualAlternateNumerator.q m m p=0→
    ‖m‖≤1→‖p‖≤1→‖θ‖≤1→‖v‖≤1→1/2≤‖den m p θ v‖→
    ‖num m p θ v/den m p θ v-jet m p θ v‖≤C*‖θ‖^3:=by
  obtain ⟨C,hC,h⟩:=bounded
  refine ⟨2*C,by positivity,?_⟩
  intro m p θ v hq hm hp ht hv hd
  have hd':0<‖den m p θ v‖:=by linarith
  have hn:den m p θ v≠0:=norm_pos_iff.mp hd'
  rw [div_sub' hn,exact_residue m p θ v hq,norm_div,norm_mul,norm_pow]
  apply (div_le_iff₀ hd').mpr
  calc
    _≤‖θ‖^3*C:=mul_le_mul_of_nonneg_left (h m p θ v hm hp ht hv) (by positivity)
    _≤2*C*‖θ‖^3*‖den m p θ v‖:=by
      have hh:=mul_le_mul_of_nonneg_left hd (show 0≤2*C*‖θ‖^3 by positivity)
      linarith only [hh]
#print axioms continuous_res
#print axioms bounded
#print axioms uniform
end Vu.DefectAlternateNumeratorRemainder
