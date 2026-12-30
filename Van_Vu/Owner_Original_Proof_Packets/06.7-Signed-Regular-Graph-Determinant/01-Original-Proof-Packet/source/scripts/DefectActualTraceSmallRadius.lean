import scripts.DefectActualVariableRadiusTail
noncomputable section
open LocalLaw Filter Vu.DefectActualLocalStarScale Vu.DefectActualVariableRadiusTail
open scoped Topology
namespace Vu.DefectActualTraceSmallRadius
/-- The already verified polynomial decay forces the genuine integer radius
to be nonzero for all sufficiently small positive heights. No floors are evaluated. -/
theorem radius_pos (d:ℕ) (γ:ℝ) (hd:3≤d) (hγ:0<γ):∀ᶠ η:ℝ in 𝓝[>] (0:ℝ),1≤radius d γ η:=by
  have ha:=exponent_pos d hd γ hγ
  have hC:ContinuousAt (fun η:ℝ=>(2*η)^(exponent d γ)) 0:=
    (show ContinuousAt (fun η:ℝ=>2*η) 0 by fun_prop).rpow_const (Or.inr ha.le)
  have ht:Tendsto (fun η:ℝ=>((d:ℝ)-1)*(2*η)^(exponent d γ)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [mul_zero,Real.zero_rpow ha.ne'] using (hC.tendsto.const_mul ((d:ℝ)-1)).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  filter_upwards [ht.eventually_lt_const zero_lt_one,self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0),
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).eventually_le_const zero_lt_one] with η hsmall hη h1
  have h:=decay d hd γ η hγ.le hη h1
  by_contra hh;have hz:radius d γ η=0:=by omega
  rw [hz,pow_zero,inv_one] at h
  exact (not_lt_of_ge h) hsmall
#print axioms radius_pos
end Vu.DefectActualTraceSmallRadius
