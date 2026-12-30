import scripts.DefectActualNativeVarianceRate
import scripts.DefectActualCommonStarIntegral
/-! The actual exceptional probability ledger is integrable even after scaling by
N. Both geometry boundary fluxes are the true uniform marked-graph fluxes. -/
noncomputable section
open LocalLaw Filter
open scoped BigOperators Classical Topology
open Vu.DefectActualNativeVarianceRate Vu.DefectActualCommonStarScale
namespace Vu.DefectActualTraceIntegralCoefficients
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def gC (d:ℕ):ℝ:=2*(c₁ d 1+c₂ d 1)
theorem exc_bound (d:ℕ) (c γ:ℝ) (hd:3≤d) (hc:0≤c) (hc₁:c<1) (hγ:0≤γ):
  ∀ᶠ N:ℕ in atTop,Nonempty (Graph N d)→∀η:ℝ,1/(N:ℝ)≤η→η≤1→
    (N:ℝ)*exc N d 4 (logarithmicRadius (c/4) d N) γ η≤6+gC d*η^(-2*γ):=by
  have h₁:=Vu.DefectActualOrdinaryFluxLimit.actual_scaled_flux_vanish d 0 c hd hc hc₁ (fun _ _=>True)
  have h₂:=Vu.DefectActualBicyclicFluxLimit.actual_scaled_flux_vanish d 1 0 c hd hc hc₁ (fun _ _=>True)
  simp only [pow_zero,mul_one] at h₁ h₂
  filter_upwards [eventually_ge_atTop 1,eventual_common_point d 1 γ hd hγ,h₁.eventually_le_const zero_lt_one,h₂.eventually_le_const zero_lt_one] with N hN hgeom h₁ h₂
  intro hG η hv h1
  have hn:(1:ℝ)≤N:=by exact_mod_cast hN
  have hn₀:0<(N:ℝ):=by linarith
  have hG' := (le_div_iff₀ hn₀).mp (hgeom hG η hv h1)
  have hf: (N:ℝ)*(2*(2/(N:ℝ)^4))≤4:=by
    have hpow:(N:ℝ)≤(N:ℝ)^4:=by simpa only [pow_one] using pow_le_pow_right₀ hn (by decide : 1≤4)
    rw [show (N:ℝ)*(2*(2/(N:ℝ)^4))=4*(N:ℝ)/(N:ℝ)^4 by ring]
    apply (div_le_iff₀ (pow_pos hn₀ _)).mpr;linarith only [hpow]
  unfold exc gC;nlinarith only [hG',hf,h₁,h₂]
theorem cap (a η:ℝ) (ha:1≤a) (hη:1/a≤η):a*((1/η+1)^2*(2/a^4))≤8:=by
  have ha₀:0<a:=by linarith
  have hη₀:0<η:=(one_div_pos.mpr ha₀).trans_le hη
  have hrec:1/η≤a:=by rw [one_div];exact (inv_le_comm₀ hη₀ ha₀).mpr (by simpa only [one_div] using hη)
  have hsq: (1/η+1)^2≤(2*a)^2:=pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hp:a^3≤a^4:=pow_le_pow_right₀ ha (by decide : 3≤4)
  rw [show a*((1/η+1)^2*(2/a^4))=(2*a)*(1/η+1)^2/a^4 by ring]
  apply (div_le_iff₀ (pow_pos ha₀ _)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hsq (by positivity : 0≤2*a),hp]
#print axioms exc_bound
#print axioms cap
end Vu.DefectActualTraceIntegralCoefficients
