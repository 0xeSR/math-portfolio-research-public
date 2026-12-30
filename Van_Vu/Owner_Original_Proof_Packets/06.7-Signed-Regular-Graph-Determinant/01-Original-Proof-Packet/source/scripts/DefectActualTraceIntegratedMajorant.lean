import Vu.DefectErrorLedger
import Mathlib.Analysis.SpecialFunctions.Integrals
/-! A scalar integrable majorant for the physical trace energy. No unproved
integrability hypothesis on the original observable is needed for the upper
bound; actual positive-height trace continuity is checked separately. -/
noncomputable section
open MeasureTheory Filter Set intervalIntegral
open scoped Topology
namespace Vu.DefectActualTraceIntegratedMajorant
def major (v w g k α p η:ℝ):ℝ:=v*η⁻¹+w*η^(α-1)+g*η^(-p)+k
theorem mono (Q:ℝ→ℝ) (v w g k α p lo hi n:ℝ) (hlo:0<lo) (hhi:lo≤hi) (hL:1/n≤lo)
    (h1:hi≤1) (hn:0<n) (hv:0≤v) (hw:0≤w) (hg:0≤g) (hk:0≤k) (hα:0<α) (hp:p<1)
    (hQ:∀η∈Icc lo hi,0≤Q η) (h:∀η∈Icc lo hi,Q η≤ major v w g k α p η):
    (∫η in lo..hi,Q η)≤ v*Real.log n+w*hi^α/α+g*hi^(1-p)/(1-p)+k*hi:=by
  have hpow(q:ℝ):ContinuousOn (fun η:ℝ=>η^q) (Icc lo hi):=continuousOn_id.rpow_const (fun η h=>Or.inl (hlo.trans_le h.1).ne')
  have hI:ContinuousOn (fun η:ℝ=>η⁻¹) (Icc lo hi):=continuousOn_id.inv₀ (fun η h=>(hlo.trans_le h.1).ne')
  have hcon:ContinuousOn (major v w g k α p) (Icc lo hi):=((continuousOn_const.mul hI).add (continuousOn_const.mul (hpow _))).add (continuousOn_const.mul (hpow _))|>.add continuousOn_const
  have hm:(∫η in lo..hi,Q η)≤∫η in lo..hi,major v w g k α p η:=by
    rw [intervalIntegral.integral_of_le hhi,intervalIntegral.integral_of_le hhi]
    apply integral_mono_of_nonneg
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with η he;exact hQ η ⟨he.1.le,he.2⟩
    · exact hcon.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with η he;exact h η ⟨he.1.le,he.2⟩
  have he(c:ℝ) (f:ℝ→ℝ) (hf:ContinuousOn f (Icc lo hi)):IntervalIntegrable (fun x=>c*f x) volume lo hi:=
    (continuousOn_const.mul hf).intervalIntegrable_of_Icc hhi
  have hi':0<hi:=hlo.trans_le hhi
  have ha:=Vu.DefectErrorLedger.integrable_power_bound lo hi (1-α) hlo.le (by linarith)
  rw [show -(1-α)=α-1 by ring,show 1-(1-α)=α by ring] at ha
  have hp':=Vu.DefectErrorLedger.integrable_power_bound lo hi p hlo.le hp
  have hh:hi/lo≤n:=(div_le_iff₀ hlo).mpr (h1.trans (by linarith only [(div_le_iff₀ hn).mp hL]))
  apply hm.trans
  unfold major;rw [intervalIntegral.integral_add ((he v _ hI).add (he w _ (hpow _)) |>.add (he g _ (hpow _))) intervalIntegrable_const,
    intervalIntegral.integral_add ((he v _ hI).add (he w _ (hpow _))) (he g _ (hpow _)),intervalIntegral.integral_add (he v _ hI) (he w _ (hpow _)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    Vu.DefectErrorLedger.logarithmic_band lo hi hlo hi']
  simp only [smul_eq_mul]
  have hc:(hi-lo)*k≤k*hi:=by nlinarith only [mul_nonneg hlo.le hk]
  apply (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hi' hlo) hh) hv) (mul_le_mul_of_nonneg_left ha hw)) (mul_le_mul_of_nonneg_left hp' hg)) hc).trans_eq
  simp only [mul_div_assoc]
#print axioms mono
end Vu.DefectActualTraceIntegratedMajorant
