import scripts.DefectActualMesoscopicSharpSlope
import scripts.DefectActualMesoscopicGraphWard
/-! The differentiated canonical multiplier is literally eta times
the derivative of the centered physical resolvent on the sampling law,
not an auxiliary spectral estimator. -/
noncomputable section
open Filter MeasureTheory Set GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical
open GeneralizedBulk.External GeneralizedBulk.External.RegularSpectralData
open Vu.DefectActualMesoscopicFilteredExpansion Vu.DefectActualMesoscopicFilterSlope
open Vu.DefectActualMesoscopicHeightMultiplier Vu.DefectActualMesoscopicGrowingBudget
open Vu.DefectActualMesoscopicPhysicalEnergy Vu.DefectActualMesoscopicCompression
open Vu.DefectActualEdgeResolventMoments Vu.DefectCanonicalSourceSpectrum
open Vu.DefectActualMesoscopicSourceSampling
namespace Vu.DefectActualMesoscopicPhysicalSlope
variable {d:ℕ}{N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω]
theorem identity(D:RegularSpectralData d N Ω)(n:ℕ)(ω:Ω)(η:ℝ)(hη:0<η)(hd:0<d)(i j:Fin 4)(s:ProposalSample (N n) d):
 (η:ℂ)*deriv (fun t:ℝ=>D.resolvent n ω (spectralParameter 0 t) (D.proposalEndpoints n ω s i) (D.proposalEndpoints n ω s j)-D.proposalMean n ω (spectralParameter 0 t) i j) η=
 ctr D n ω (fun x=>full x η) i j s:=by
 let g:=fun k:Fin (N n)=>D.eigenvalue n ω k
 let Y:=fun k:Fin (N n)=>(D.centeredProposalQuadratic n ω k i j s:ℂ)
 have H(k:Fin (N n)):HasDerivAt (fun t:ℝ=>(N n:ℂ)⁻¹*(1/f (g k) t)*Y k)
   ((N n:ℂ)⁻¹*(Complex.I/(f (g k) η)^2)*Y k) η:=by
   have hf:=Vu.DefectActualMesoscopicRatioDerivative.factor (g k) η;change HasDerivAt (f (g k)) (-Complex.I) η at hf
   have hn:f (g k) η≠0:=by intro e;have h:=congrArg Complex.im e;simp [f] at h;linarith
   have hp:HasDerivAt (fun t:ℝ=>1/f (g k) t) (Complex.I/(f (g k) η)^2) η:=by convert (hasDerivAt_const η (1:ℂ)).div hf hn using 1;ring
   exact (hp.const_mul _).mul_const _
 have h:=HasDerivAt.sum (u:=Finset.univ) (fun k _=>H k)
 have he:(fun t:ℝ=>D.resolvent n ω (spectralParameter 0 t) (D.proposalEndpoints n ω s i) (D.proposalEndpoints n ω s j)-D.proposalMean n ω (spectralParameter 0 t) i j)=ᶠ[nhds η]
   (fun t=>∑k:Fin (N n),(N n:ℂ)⁻¹*(1/f (g k) t)*Y k):=by
   filter_upwards [lt_mem_nhds hη] with t ht
   have hz:(spectralParameter 0 t).im≠0:=by simpa using ht.ne'
   simpa only [g,Y,one_div,f,spectralParameter,Complex.ofReal_zero,zero_add] using D.centered_proposal_resolvent_expansion n ω hd (spectralParameter 0 t) hz i j s
 rw [(h.congr_of_eventuallyEq he).deriv];unfold ctr
 rw [D.centered_spectralMultiplier_proposal_expansion n ω hd,Finset.mul_sum];apply Finset.sum_congr rfl;intro k _
 unfold full g Y;ring
def physical {N d:ℕ}(G:Graph N d)(η:ℝ)(i j:Fin 4)(s:Pair G):ℂ:=
 (η:ℂ)*deriv (fun t:ℝ=>cen (ent G t i j) s) η
theorem sample {d:ℕ}(N:ℕ→ℕ)(hn:∀n,0<N n)(hl:Tendsto N atTop atTop)
 (n:ℕ)(ω:UniformEnsemble d N)(η:ℝ)(hη:0<η)(hd:0<d)(i j:Fin 4)(s:ProposalSample (N n) d):
 physical (localGraph (ω n)) η i j (pair (ω n) s)=ctr (canonicalSpectralData d N hn hl) n ω (fun x=>full x η) i j s:=by
 let D₀:=canonicalSpectralData d N hn hl
 have he(t:ℝ)(v:ProposalSample (N n) d):D₀.resolvent n ω (spectralParameter 0 t) (D₀.proposalEndpoints n ω v i) (D₀.proposalEndpoints n ω v j)=ent (localGraph (ω n)) t i j (pair (ω n) v):=by
   rw [Vu.DefectActualMesoscopicGraphWard.matrix d N hn hl n ω t];rfl
 rw [←identity D₀ n ω η hη hd i j s];unfold physical;congr 2;funext t
 rw [←D₀.proposalMean_integral_entry n ω hd];simp_rw [he];rw [expected (ω n) (hn n) hd];rfl
#print axioms identity
#print axioms sample
end Vu.DefectActualMesoscopicPhysicalSlope
