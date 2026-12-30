import GeneralizedBulk.ProvedRegularGraphUniversality
import GeneralizedBulk.Graph.BulkScalarTightness
import scripts.DefectCanonicalSourceSpectrum
import scripts.DefectActualMicroscopicTransfer
/-! One of the actual, previously open probability inputs to smoothing
removal. The HHW anchored count tails include the imaginary-part cap; no
branch selection, additional rigidity hypothesis or eigenvalue ordering
is assumed, even at the literal height 1/(N sigma). -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open scoped Topology ENNReal BigOperators Classical
namespace GeneralizedBulk.External.RegularSpectralData
open Graph GeneralizedBulk.Counting GeneralizedBulk.Analysis GeneralizedBulk.Gaussian
open GeneralizedBulk.Exterior GeneralizedBulk.KestenMcKay GeneralizedBulk.Entropy.ChannelRates
variable {d:ℕ} {N:ℕ→ℕ} {Ω:Type*} [MeasurableSpace Ω]
set_option maxHeartbeats 1800000 in
theorem anchor_cap_without_estimate_premises (D:RegularSpectralData d N Ω) (P:Measure Ω) [IsProbabilityMeasure P]
 (hUniform:∀n,Measure.map (D.spectralRegularGraph n) P=regularGraphLaw (N n) d)
 (hd:3≤d) (E sigma:ℝ)(hE:E^2<4*((d:ℝ)-1))(hsigma:0<sigma):
 ∀ε:ℝ≥0∞,0<ε→∃B:ℝ,∀n,P {ω|B<‖(D.microscopicCountingState n ω E sigma 0).val.2‖}≤ε:=by
 let HC:=D.provedHYCoarseInput P hUniform hd
 obtain ⟨K,gap,L,hK,_,hgap,hbulk,hwindow,hL⟩:=exists_compact_bulk_window d E hE
 let c:=entropyHeight 2 d HC.rigidity_exponent
 have hc:=canonical_entropy_height_bounds d HC.rigidity_exponent HC.rigidity_exponent_pos
 change 0<c ∧ c<channelNoiseExponent (channelTheta 1 d) ∧ c<channelNoiseExponent (channelTheta 2 d) ∧ c<HC.rigidity_exponent ∧ c≤1/16 at hc
 let HL:=D.provedHYLocalStarInput P hUniform hd K c hc.1 (by linarith [hc.2.2.2.2])
 obtain ⟨alpha,hα,_,hχ⟩:=exists_strict_mesoscopic_exponent d HC.rigidity_exponent HL.local_exponent c
   HL.local_exponent_pos HL.height_range.1 hc.2.2.2.1 (by linarith [HL.height_range.2])
 let HM:=D.provedHYMesoscopicInput P hUniform hd Set.univ alpha hα
 exact (D.HY_bulk_anchor_tails_and_subsequence hUniform hd HC K hK hbulk c
   hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 HL HM hχ.le E (Set.mem_univ E) gap hgap hwindow L hL sigma 0 hsigma).1
end GeneralizedBulk.External.RegularSpectralData
namespace Vu.DefectActualHHWScalarCap
open Vu.DefectCanonicalSourceSpectrum Vu.DefectActualMicroscopicTransfer
def anchor {n d:ℕ} (g:RegularGraph n d) (sigma:ℝ):ℂ:=
 microscopicResolvent (fun i=>(n:ℝ)*sigma*(CanonicalSpectrum.graphValue g i-0)) (0/sigma) Complex.I
theorem actual_cap_eq_im {n d:ℕ} (g:RegularGraph n d)(hn:0<n)(hd:3≤d):
 microscopicCap (localGraph g)=(anchor g (densityZero d)).im:=by
 rw [microscopicCap_eq_sum _ hn hd,anchor,microscopicResolvent_im_I_eq_weight]
 have hs:=source_test_sum g (fun x:ℝ=>1/(1+((n:ℝ)*densityZero d*x)^2))
 simpa only [scaledEigenvalue,microScale,nevanlinnaWeight,sub_zero,one_div] using hs.symm
theorem actual (d:ℕ) (hd:3≤d) (N:ℕ→ℕ) (hN:∀n,0<N n) (hlim:Tendsto N atTop atTop) [∀n,Nonempty (RegularGraph (N n) d)]:
 ∀ε:ℝ,0<ε→∃R:ℝ,0<R ∧∀n,(Vu.DefectUniformGraphEndpoint.regularGraphLaw (N n) d).real {g|R < microscopicCap g}<ε:=by
 let D:=canonicalSpectralData d N hN hlim;let P:=uniformEnsembleLaw d N
 have hE:(0:ℝ)^2<4*((d:ℝ)-1):=by
   have hd':(3:ℝ)≤d:=by exact_mod_cast hd
   nlinarith only [hd']
 have h:=D.anchor_cap_without_estimate_premises P (canonicalSpectralData_uniform d N hN hlim) hd 0 (densityZero d) hE (densityZero_pos d hd)
 intro ε hε;have he:0<ε/2:=half_pos hε
 obtain ⟨B,hB⟩:=h (ENNReal.ofReal (ε/2)) (ENNReal.ofReal_pos.mpr he)
 refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩;intro n
 have hphys:∀ω:UniformEnsemble d N,(D.microscopicCountingState n ω 0 (densityZero d) 0).val.2=anchor (ω n) (densityZero d):=fun _=>rfl
 have hm:MeasurableSet {g:RegularGraph (N n) d|max 1 B < microscopicCap (localGraph g)}:=Set.toFinite _ |>.measurableSet
 have hp:(regularGraphLaw (N n) d) {g|max 1 B < microscopicCap (localGraph g)}=P {ω|max 1 B < microscopicCap (localGraph (ω n))}:=by
   rw [←uniformEnsembleLaw_map_eval d N n,Measure.map_apply (measurable_pi_apply n) hm];rfl
 have hsubset:{ω:UniformEnsemble d N|max 1 B < microscopicCap (localGraph (ω n))}⊆{ω|B<‖(D.microscopicCountingState n ω 0 (densityZero d) 0).val.2‖}:=by
   intro ω hx;change B<‖_‖;rw [hphys];apply (le_max_right 1 B).trans_lt
   exact hx.trans_le ((actual_cap_eq_im (ω n) (hN n) hd).le.trans (Complex.im_le_norm _))
 have hbound:((regularGraphLaw (N n) d) {g|max 1 B < microscopicCap (localGraph g)})≤ENNReal.ofReal (ε/2):=by rw [hp];exact (measure_mono hsubset).trans (hB n)
 change ((regularGraphLaw (N n) d) {g|max 1 B < microscopicCap (localGraph g)}).toReal<ε
 exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal he.le)).trans_lt (half_lt_self hε)
#print axioms GeneralizedBulk.External.RegularSpectralData.anchor_cap_without_estimate_premises
#print axioms actual_cap_eq_im
#print axioms actual
end Vu.DefectActualHHWScalarCap
