import scripts.DefectActualHHWScalarCap
import GeneralizedBulk.Graph.BulkCenteredFieldConvergence
/-! The finite-to-window error for the *physical* HHW microscopic
Gaussian-marked four-port matrix, at the central energy and any fixed
nonreal point, on the original ensemble. No uniformity/rigidity/local-law
premises are given by the caller. -/
noncomputable section
open Filter Set MeasureTheory BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open GeneralizedBulk.Counting GeneralizedBulk.Analysis GeneralizedBulk.Gaussian
open GeneralizedBulk.Entropy.ChannelRates
open scoped Topology BigOperators Classical
namespace Vu.DefectActualSignedFieldTruncation
set_option maxHeartbeats 2500000
theorem centralBulk (d:ℕ)(hd:3≤d):(0:ℝ)^2<4*((d:ℝ)-1):=by
 have hd':3≤(d:ℝ):=by exact_mod_cast hd
 nlinarith only [hd']
theorem actual (d:ℕ)(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (w:GraphNonreal)(R:ℕ→ℝ)(hR:∀k:ℕ,(k:ℝ)+1≤R k)(r:ℕ→ℕ)(hr:StrictMono r)(i j:Fin 4):
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let parameters:=Parameters.regular d 0 (by exact_mod_cast hd) (centralBulk d hd)
 ∀ε δ:ℝ,0<ε→0<δ→∃k₀:ℕ,∀k:ℕ,k₀≤k→∀ᶠ n in atTop,
 (P.prod (uniformOrientedProposals (N (r n)) d)).real {z|ε<‖D.microscopicCenteredMatrix (r n) 0 parameters w z i j-D.microscopicWindowMatrix (r n) 0 parameters (R k) w z i j‖}≤δ:=by
 intro D P parameters
 have hU:=canonicalSpectralData_uniform d N hn hi
 let HC:=D.provedHYCoarseInput P hU hd
 obtain ⟨K,gap,L,hK,_,hgap,hbulk,hwindow,hL⟩:=exists_compact_bulk_window d 0 (centralBulk d hd)
 let c:=entropyHeight 2 d HC.rigidity_exponent
 have hc:=canonical_entropy_height_bounds d HC.rigidity_exponent HC.rigidity_exponent_pos
 change 0<c ∧ c<channelNoiseExponent (channelTheta 1 d) ∧ c<channelNoiseExponent (channelTheta 2 d) ∧ c<HC.rigidity_exponent ∧ c≤1/16 at hc
 let HL:=D.provedHYLocalStarInput P hU hd K c hc.1 (by linarith [hc.2.2.2.2])
 obtain ⟨alpha,hα,hα₁,hχ⟩:=exists_strict_mesoscopic_exponent d HC.rigidity_exponent HL.local_exponent c
   HL.local_exponent_pos HL.height_range.1 hc.2.2.2.1 (by linarith [HL.height_range.2])
 let HM:=D.provedHYMesoscopicInput P hU hd Set.univ alpha hα
 let HG:=D.provedHYGeometryInput P hU hd
 exact D.HY_microscopic_fixedCovariance_truncation_probability hU hd HC K hK hbulk c hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 HL HM hα₁ hχ 0 (mem_univ (0:ℝ)) gap hgap hwindow L hL (0:ℝ) parameters (by simp only [parameters,Parameters.regular_p]) HG w R hR r hr i j
#print axioms actual
end Vu.DefectActualSignedFieldTruncation
