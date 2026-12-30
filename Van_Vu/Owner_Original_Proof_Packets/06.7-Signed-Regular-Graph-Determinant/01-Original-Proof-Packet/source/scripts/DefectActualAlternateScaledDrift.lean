import scripts.DefectActualAlternateNativeError
import scripts.DefectActualAlternateJetWindow
/-! The actual alternate switched half-drift at physical height has a
deterministic continuous majorant, for every bounded mark of the graph. -/
noncomputable section
open LocalLaw Filter MeasureTheory Set
open scoped Topology Classical BigOperators
open Vu.DefectActualTraceWindowEnvelope Vu.DefectActualTreeCavityNormalization Vu.DefectActualUniformStarScales
 Vu.DefectActualNativeMomentWindow Vu.DefectActualNativeVarianceRate Vu.DefectActualAlternateNativeError
 Vu.DefectActualAlternateJetWindow Vu.DefectActualTraceIntegratedMajorant Vu.DefectActualTraceIntegralCoefficients
 Vu.DefectActualVariableRadiusTail Vu.DefectActualSourceRescaling Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualAlternateScaledDrift
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def q (d N:ℕ) (β γ η:ℝ):ℝ:=major (b d N β) (coef d*2^(exponent d γ)) (gC d) 6 (exponent d γ) (2*γ) η
def val (d N:ℕ) (c β γ η:ℝ) (hd:3≤d) (F:Graph N d→ℂ):ℂ:=
    alt N d (logarithmicRadius (c/4) d N) (Vu.DefectActualLocalStarScale.radius d γ η) η (spec N d β η hd) F
theorem point (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
  ∃C K:ℝ,0≤C ∧0≤K ∧∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let η:=w.2;let R:=logarithmicRadius (c/4) d N
    Nonempty (Graph N d) → 1/(N:ℝ)≤η → Real.log (N:ℝ)^400≤(N:ℝ)*(param d η).im →
    ∀F:Graph N d→ℂ,(∀G,‖F G‖≤1) →
    (N:ℝ)*‖val d N c β γ η hd F‖≤C*q d N β γ η+ledger N d R K η:=by
  obtain ⟨C,hC,ha⟩:=Vu.DefectActualAlternateNativeError.actual d 4 c β γ hd hc hc₁ hβ hβc hγ hγβ
  obtain ⟨K,hK,hp⟩:=Vu.DefectActualAlternateJetWindow.point
  refine ⟨C,K,hC,hK,?_⟩
  have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  have hη':Tendsto Prod.snd joint (𝓝[>] (0:ℝ)):=tendsto_snd
  filter_upwards [ha,hn'.eventually (exc_bound d c γ hd hc.le hc₁ hγ.le),hn'.eventually (eventually_ge_atTop 1),
    hη'.eventually (self_mem_nhdsWithin : ∀ᶠ y:ℝ in 𝓝[>] 0,0<y),
    (hη'.mono_right nhdsWithin_le_nhds).eventually_le_const (by norm_num : (0:ℝ)<1)] with w hh hz hN hη h1
  intro N η R hG hv hX F hF
  letI:=hG
  let r:=Vu.DefectActualLocalStarScale.radius d γ η;let P:=spec N d β η hd
  have hn:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hcst:(N:ℝ)*(U d N β γ η*normalized N η)=b d N β*η⁻¹+coef d*2^(exponent d γ)*η^(exponent d γ-1):=by
    unfold U normalized;rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hη.le,Real.rpow_sub_one hη.ne'];field_simp [hn.ne',hη.ne'];ring
  have hq:(N:ℝ)*(U d N β γ η*normalized N η+exc N d 4 R γ η)≤q d N β γ η:=by
    rw [mul_add,hcst];unfold q major
    have ht:=hz hG η hv h1
    rw [neg_mul] at ht
    linarith only [ht]
  have ht:=mul_le_mul_of_nonneg_left (hh hG hv hX F hF) hn.le
  have hnorm:∀G:Graph N d,‖if P G then F G else 0‖≤1:=by intro G;split <;> simp_all only [norm_zero,zero_le_one]
  have hj:=hp N d R η (by omega) hd hη h1 (fun G=>if P G then F G else 0) hnorm
  rw [←Vu.DefectActualAlternateFiniteDrift.mixed_joint] at hj
  have htri:‖alt N d R r η P F‖≤‖alt N d R r η P F-proxy N d R η P F‖+‖proxy N d R η P F‖:=by
    simpa only [sub_add_cancel] using norm_add_le (alt N d R r η P F-proxy N d R η P F) (proxy N d R η P F)
  change (N:ℝ)*‖alt N d R r η P F‖≤_
  apply (mul_le_mul_of_nonneg_left htri hn.le).trans
  rw [mul_add];apply add_le_add _ hj
  apply ht.trans;rw [mul_left_comm];exact mul_le_mul_of_nonneg_left hq hC
#print axioms point
end Vu.DefectActualAlternateScaledDrift
