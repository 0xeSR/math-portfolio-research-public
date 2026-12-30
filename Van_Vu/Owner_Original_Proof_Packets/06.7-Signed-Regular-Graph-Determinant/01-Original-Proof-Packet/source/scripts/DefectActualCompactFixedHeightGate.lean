import scripts.DefectActualCompactCoarseTransfer
import scripts.DefectActualCompactGeometryVariance
import scripts.DefectActualCompactFiniteDerivative
import scripts.DefectActualMesoscopicStochasticEndpoint
noncomputable section
open Filter
open scoped Topology Classical BigOperators
open Vu.DefectUniformGraphEndpoint Vu.DefectUniformGraphTransportLedger Vu.DefectActualOrderedTransportAssembly
open Vu.DefectActualBicyclicFlux Vu.DefectActualSwitchTransportODE Vu.DefectGeometryConditionedBand
namespace Vu.DefectActualCompactFixedHeightGate
theorem bound (N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (h H:ℝ)(hh:0<h)(hH:h≤H)(u:ℝ):
 ∃K:ℝ,∀ᶠ n in atTop,∀η∈Set.Icc h H,‖deriv (conditionedChar (N n) d (geo (N n) d) u) η‖≤K/Real.sqrt (Real.log (N n:ℝ)):=by
 let c:ℝ:=1/2;let b:ℝ:=1/128
 obtain ⟨E,hE,he⟩:=Vu.DefectActualCompactGeometryVariance.energy d c b h H hd (by norm_num[c]) (by norm_num[c]) (by norm_num[b]) (by norm_num[c,b]) hh hH
 let K:=Vu.DefectActualCompactWeightedTrace.K d h H E |u|
 refine ⟨2*|u| * K,?_⟩
 have hf:=Vu.DefectActualOrdinaryFluxLimit.actual_scaled_flux_vanish d 0 c hd (by norm_num[c]) (by norm_num[c]) (fun _ _=>True)
 have hhalf:=Vu.DefectActualGeometryMass.half d c hd (by norm_num[c]) (by norm_num[c])
 filter_upwards [hi.eventually he,hi.eventually hhalf,hi.eventually (hf.eventually_le_const zero_lt_one),hi.eventually (LocalLaw.eventually_log_ge_nat 1)] with n hcost hfrac hflux hlog
 let N':=N n;let R:=LocalLaw.logarithmicRadius (c/4) d N'
 have hn':0<N':=Nat.zero_lt_one.trans (hn n)
 have hnR:0<(N':ℝ):=Nat.cast_pos.mpr hn'
 change (N':ℝ)*Real.log (N':ℝ)^0*Vu.DefectActualOrdinaryFluxLimit.flux N' d R (fun _=>True)≤1 at hflux
 simp only [pow_zero,mul_one] at hflux
 have hf':Vu.DefectActualOrdinaryFluxLimit.flux N' d R (fun _=>True)≤1/(N':ℝ):=by apply (le_div_iff₀ hnR).mpr;simpa only [mul_comm] using hflux
 have hx:1≤Real.sqrt (Real.log (N':ℝ)):=by simpa using Real.sqrt_le_sqrt hlog
 have ht:|phaseScale N' u|≤|u|:=by rw [phaseScale,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)];exact div_le_self (abs_nonneg _) hx
 intro η hη
 apply Vu.DefectActualCompactFiniteDerivative.actual R η u K hd hn' (hh.trans_le hη.1) (hfrac inferInstance)
 intro t htu
 exact Vu.DefectActualCompactWeightedTrace.actual R η h H t |u| E hd hn' hh hη.1 hη.2 (htu.trans ht) hE (hcost inferInstance η hη.1 hη.2) hf'
theorem coarse(N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]:
 ∀h:ℝ,0<h→∀u:ℝ,Tendsto (fun n=>charAtHeight (N n) d u h) atTop (𝓝 1):=
 Vu.DefectActualCompactCoarseTransfer.actual N d hd hn hi (bound N d hd hn hi)
theorem magnitude {m:ℕ}(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) (m+2))]:
 Tendsto (fun n=>realLaw (N n) (m+2)) atTop (𝓝 Vu.DefectLevyBridge.standardNormal) ∧
 Tendsto (fun n=>(regularGraphLaw (N n) (m+2)).real {g|detReal g=0}) atTop (𝓝 0):=by
 exact Vu.DefectActualMesoscopicStochasticEndpoint.magnitude hm N hn hi (fun h hh _ u=>coarse N (m+2) (by omega) hn hi h hh u)
#print axioms bound
#print axioms coarse
#print axioms magnitude
end Vu.DefectActualCompactFixedHeightGate
