import scripts.DefectActualTraceWindowEnvelope
import scripts.DefectTransportCoefficient
/-! The original polylog/N smooth cutoff lies in the native source band,
and the sole logarithmic error has a vanishing degree-dependent coefficient. -/
noncomputable section
open LocalLaw Filter
open scoped Topology
open Vu.DefectActualTraceWindowEnvelope Vu.DefectActualTreeCavityNormalization Vu.DefectActualSourceRescaling
 Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualTraceOriginalCutoff
theorem eligible (N d:ℕ) (η:ℝ) (hd:3≤d) (hN:0<N) (hlog:1≤Real.log (N:ℝ)) (hf:factor d≤Real.log (N:ℝ)) (hη:etaLower N 401≤η):
  1/(N:ℝ)≤η ∧ Real.log (N:ℝ)^400≤(N:ℝ)*(param d η).im:=by
  let L:=Real.log (N:ℝ)
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  have hf₀:=factor_pos d hd
  have hw:1≤L^401:=one_le_pow₀ hlog
  have hh:L^401≤η*(N:ℝ):=(div_le_iff₀ hn).mp hη
  refine ⟨((div_le_iff₀ hn).mpr (hw.trans hh)),?_⟩
  have h₁:L^400*factor d≤L^401:=by rw [pow_succ];exact mul_le_mul_of_nonneg_left hf (by dsimp [L];positivity)
  have h₀:(param d η).im=η/factor d:=by simp [param,Complex.div_ofReal_im,Complex.mul_im]
  rw [h₀,←mul_div_assoc];apply (le_div_iff₀ hf₀).mpr
  exact (h₁.trans hh).trans_eq (mul_comm _ _)
theorem logterm (d:ℕ) (β K:ℝ) (hβ:0<β):
   Tendsto (fun N:ℕ=>K*(2*b d N β+1/(N:ℝ))*Real.log (N:ℝ)) atTop (𝓝 0):=by
  have hh:=Vu.DefectActualHYEnvelopeLimit.weighted d 200 1 β hβ (by decide)
  simp only [pow_one] at hh
  have hv:Tendsto (fun N:ℕ=>Real.log (N:ℝ)/(N:ℝ)) atTop (𝓝 0):=by simpa only [Real.rpow_one] using ((log_rpow_isLittleO_nat 1 1 zero_lt_one).tendsto_div_nhds_zero)
  let c:ℝ:=2*sourceUniformLawConstant d/factor d
  have hc:Tendsto (fun N:ℕ=>K*(c*(Real.log (N:ℝ)*Vu.DefectActualHYEnvelopeLimit.band d N 200 β)+Real.log (N:ℝ)/(N:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero,zero_add,add_zero] using (((hh.const_mul c).add hv).const_mul K)
  apply hc.congr;intro N;unfold c b;ring
#print axioms eligible
#print axioms logterm
end Vu.DefectActualTraceOriginalCutoff
