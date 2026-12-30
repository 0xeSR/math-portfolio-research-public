import scripts.DefectActualHHWScalarCap
import GeneralizedBulk.Graph.WindowBulkFactorization
/-! Stable finite-window Gaussian marks for the literal central-energy
graph ensemble. The bounded measurable weight can depend arbitrarily on
the graph, including its true sign, nonreal determinant phase and its
normalized magnitude. No independence of those weights is presumed. -/
noncomputable section
open Filter Set MeasureTheory BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open scoped Topology BigOperators Classical
namespace Vu.DefectActualSignedMarkedWindow
open GeneralizedBulk.Gaussian GeneralizedBulk.Entropy.ChannelRates
theorem actual {d m:ℕ}(hd:3≤d)(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (R:ℝ)(leaf:Fin d)(F:BoundedContinuousFunction ((Fin m × Fin 4)→ℝ) ℝ)(weight:(n:ℕ)→RegularGraph (N n) d→ℂ)(C:ℝ)(hC:∀n g,‖weight n g‖≤C):
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let σ:=Vu.DefectActualMicroscopicTransfer.densityZero d
 let H:=fun n (ω:UniformEnsemble d N)=>weight n (ω n)
 Tendsto (fun n=>(∫ ω,D.windowCountWeight n 0 σ R m (H n) ω*
      (↑(∫ x,F x ∂D.twoEdgeLaw n ω
        (D.paddedWindowSelection n ω 0 σ (-R) R (fun _=>D.bulkPaddingIndex 0 m n)) leaf):ℂ) ∂P)-
      (∫ ω,D.windowCountWeight n 0 σ R m (H n) ω ∂P)*
        (↑(∫ x,F x ∂finiteMarkLaw 0 m):ℂ)) atTop (𝓝 0):=by
 intro D P σ H
 have hU:=canonicalSpectralData_uniform d N hn hi
 let HC:=D.provedHYCoarseInput P hU hd
 have hd':3≤(d:ℝ):=by exact_mod_cast hd
 have hr:0<(d:ℝ)-1:=by linarith
 have hE:(0:ℝ)^2<4*((d:ℝ)-1):=by nlinarith
 obtain ⟨J,gap,L,hJ,h0,hgap,hbulk,hwindow,hL⟩:=exists_compact_bulk_window d 0 hE
 let c:=entropyHeight 2 d HC.rigidity_exponent
 have hc:=canonical_entropy_height_bounds d HC.rigidity_exponent HC.rigidity_exponent_pos
 change 0<c ∧ c<channelNoiseExponent (channelTheta 1 d) ∧ c<channelNoiseExponent (channelTheta 2 d) ∧ c<HC.rigidity_exponent ∧ c≤1/16 at hc
 let HL:=D.provedHYLocalStarInput P hU hd J c hc.1 (by linarith [hc.2.2.2.2])
 have hstr:∀x∈({0}:Set ℝ),|x|<2*Real.sqrt ((d:ℝ)-1):=by
   intro x hx;obtain rfl:=Set.mem_singleton_iff.mp hx;rw [abs_zero];exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hr)
 let BS:=D.provedBSQualitativeInput P hU hd {0} isCompact_singleton hstr
 have hw:Icc (0-gap) (0+gap)⊆J:=by
   intro x hx;apply hwindow;exact ⟨by linarith only [hx.1,hgap],by linarith only [hx.2,hgap]⟩
 have hH:∀n,Measurable (H n):=fun n=>(measurable_of_finite (weight n)).comp (measurable_pi_apply n)
 have hh:=D.BS_window_count_factorization_of_bulk_entropy hm P hU {0} BS HC J hJ hbulk c hc.2.1 hc.2.2.2.1 hc.2.2.2.2 HL
    0 σ R gap (Vu.DefectActualMicroscopicTransfer.densityZero_pos _ hd) (Set.mem_singleton _) hgap hw leaf F H hH C (fun n ω=>hC n (ω n))
 simpa only [zero_div] using hh
#print axioms actual
end Vu.DefectActualSignedMarkedWindow
