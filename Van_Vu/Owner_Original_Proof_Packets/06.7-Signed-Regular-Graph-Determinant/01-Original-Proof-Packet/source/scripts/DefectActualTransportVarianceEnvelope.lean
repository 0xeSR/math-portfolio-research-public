import scripts.DefectActualTransportVarianceSplice
import scripts.DefectActualCovarianceTransportEnvelope
/-! Unconditional original-window stochastic variance and mixed-drift
bounds for the literal graph log determinant, with explicit vanishing
ordinary integral and no assumed pointwise-in-height local limit. -/
noncomputable section
open LocalLaw Filter Set MeasureTheory
open scoped Classical BigOperators Topology
open Vu.DefectActualTraceWindowEnvelope Vu.DefectActualAlternateScaledDrift Vu.DefectActualNativeMomentWindow
 Vu.DefectActualLocalStarScale Vu.DefectActualOrdinaryRejection Vu.DefectUniformGraphEndpoint
 Vu.DefectActualWardPoleToTransport Vu.DefectReversiblePhaseStationarity Vu.DefectActualRegularSwitchLaw
namespace Vu.DefectActualTransportVarianceEnvelope
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
open Vu.DefectActualTransportVarianceSplice
def bound (N d R:ℕ) (β γ K C η:ℝ):ℝ:=K*q d N β γ η+64*Vu.DefectActualCovarianceTransportEnvelope.major N d R β γ C η+8*((Vu.DefectActualWardCenterWindow.ledger N d R η+2)+1)
theorem terms (N d R:ℕ) (β γ K C lo H:ℝ) (hd:3≤d) (hlo:0<lo) (hband:lo≤H):
    IntervalIntegrable (fun η=>K*q d N β γ η) volume lo H ∧
    IntervalIntegrable (fun η=>Vu.DefectActualCovarianceTransportEnvelope.major N d R β γ C η) volume lo H ∧
    IntervalIntegrable (fun η=>Vu.DefectActualWardCenterWindow.ledger N d R η+2) volume lo H:=by
  have hrec:ContinuousOn (fun η:ℝ=>η⁻¹) (Icc lo H):=continuousOn_id.inv₀ (fun η h=>(hlo.trans_le h.1).ne')
  have hqcon:ContinuousOn (q d N β γ) (Icc lo H):=by
    have hh:(∀a:ℝ,ContinuousOn (fun η:ℝ=>η^a) (Icc lo H)):=fun a=>continuousOn_id.rpow_const (fun η h=>Or.inl (hlo.trans_le h.1).ne')
    exact ((continuousOn_const.mul hrec).add (continuousOn_const.mul (hh _))).add (continuousOn_const.mul (hh _)) |>.add continuousOn_const
  have hqI:IntervalIntegrable (q d N β γ) volume lo H:=hqcon.intervalIntegrable_of_Icc hband
  have heI:=Vu.DefectActualTracePositiveHeightContinuity.integrable (N:=N) R lo H hd hlo hband
  have hsI:=Vu.DefectActualQuadraticTraceIntegral.integrable N d R lo H hlo hband
  exact ⟨hqI.const_mul K,(hqI.const_mul C).add (((intervalIntegrable_const.add heI).add hsI).const_mul _),(heI.add ((hrec.intervalIntegrable_of_Icc hband).const_mul _)).add intervalIntegrable_const⟩
set_option maxHeartbeats 2000000 in
theorem actual (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
  ∃K C:ℝ,0≤K ∧0≤C ∧∀ε:ℝ,0<ε→∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let H:=w.2;let lo:=etaLower N 401;let R:=logarithmicRadius (c/4) d N
  Nonempty (Graph N d)→lo≤H→(∀η∈Icc lo H,∀u:ℝ,|u|≤1→
    let p:=admiss R (radius d γ η) (spec N d β η hd);let V:=(N:ℂ)*avg p η u (fun s=>(a η p s:ℂ)^2)
    let O:=(N:ℂ)*avg p η u (fun s=>(a η p s:ℂ)*(b η s:ℂ))
    ‖V-8*pole N d R η u‖≤ bound N d R β γ K C η ∧ ‖O+pole N d R η u‖≤ bound N d R β γ K C η) ∧
    (∫η in lo..H,bound N d R β γ K C η)<ε:=by
  obtain ⟨K,hK,ha⟩:=Vu.DefectActualPairCostEnvelope.envelope d c β γ hd hc hc₁ hβ hβc hγ hγβ
  obtain ⟨C,hC,hb⟩:=Vu.DefectActualCovarianceTransportEnvelope.envelope d c β γ hd hc hc₁ hβ hβc hγ hγβ
  refine ⟨K,C,hK,hC,?_⟩;intro ε hε
  let δ:=ε/1024;have hδ:0<δ:=by unfold δ;positivity
  have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  have hh':Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
  filter_upwards [ha δ hδ,hb δ hδ,Vu.DefectActualWardReleasedWindow.envelope d c β γ hd hc hc₁ hβ hβc hγ hγβ δ hδ,
     hn'.eventually (eventually_ge_atTop 2),hh'.eventually_lt_const hδ] with w h₁ h₂ h₃ hN hH
  intro N H lo R hG hband
  have hlo:0<lo:=Vu.DefectTransportCoefficient.etaLower_pos N 401 (by omega)
  obtain ⟨hpa,hia⟩:=h₁ hG hband;obtain ⟨hpb,hib⟩:=h₂ hG hband;obtain ⟨hpc,hic⟩:=h₃ hG hband
  constructor
  · intro η hη u hu p V O;have hpos:=hlo.trans_le hη.1
    let M:=Vu.DefectActualCovarianceTransportEnvelope.major N d R β γ C η;let W:=Vu.DefectActualWardCenterWindow.ledger N d R η+2
    have hw:=hpc η hη (F η u) (fun G=>(phase_norm _ _).le)
    have hh(v:ℝ)(hv:v=u ∨ v= -u)(b:Bool)(i j k t:Fin 4)(hij:i≠j)(hkt:k≠t):‖Vu.DefectActualCovarianceNativeWindow.diff N d R γ β η v hd b i j k t‖≤M:=by
      apply hpb η hη v b i j k t _ hij hkt;rcases hv with rfl|rfl <;> simpa using hu
    obtain ⟨hv,ho⟩:=Vu.DefectActualTransportVarianceSplice.finite R η γ β u M W hd hpos hh hw
    have hM:0≤M:=(norm_nonneg _).trans (hh u (Or.inl rfl) true 0 1 0 1 (by decide) (by decide))
    have hW:0≤W:=(div_nonneg (norm_nonneg _) hpos.le).trans hw
    have hA:=hpa η hη 0;have hB:=hpa η hη 1
    unfold bound;change ‖V-8*pole N d R η u‖≤K*q d N β γ η+64*M+8*(W+1) ∧ ‖O+pole N d R η u‖≤K*q d N β γ η+64*M+8*(W+1)
    change (N:ℝ)*Vu.DefectActualPairCostWindow.avg 0 N d R β γ η hd≤K*q d N β γ η at hA
    change (N:ℝ)*Vu.DefectActualPairCostWindow.avg 1 N d R β γ η hd≤K*q d N β γ η at hB
    exact ⟨hv.trans (by linarith only [hA]),ho.trans (by linarith only [hB,hM,hW])⟩
  · obtain ⟨i₁,i₂,i₃⟩:=terms N d R β γ K C lo H hd hlo hband
    unfold bound
    rw [intervalIntegral.integral_add (i₁.add (i₂.const_mul 64)) ((i₃.add intervalIntegrable_const).const_mul 8),
      intervalIntegral.integral_add i₁ (i₂.const_mul 64),intervalIntegral.integral_const_mul 64,
      intervalIntegral.integral_const_mul 8,intervalIntegral.integral_add i₃ intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,mul_one]
    change H<δ at hH;unfold δ at hia hib hic hH;linarith only [hia,hib,hic,hH,hlo,hε]
#print axioms terms
#print axioms actual
end Vu.DefectActualTransportVarianceEnvelope
