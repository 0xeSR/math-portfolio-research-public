import scripts.DefectActualSignedMarkedWindow
import GeneralizedBulk.Graph.WindowMarkLimit
/-! Retain the entire anchored counting state, local ordered window, and any
two bounded (or even merely measurable) graph marks when identifying a
finite-dimensional weak limit of physical Gaussian eigenvector labels. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open GeneralizedBulk.Analysis GeneralizedBulk.Counting GeneralizedBulk.Gaussian GeneralizedBulk.Entropy.ChannelRates
open scoped Topology BigOperators Classical BoundedContinuousFunction
namespace Vu.DefectActualSignedStableProduct
set_option maxHeartbeats 1800000
theorem arbitrary {d m:ℕ}(hd:3≤d)(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (R:ℝ)(leaf:Fin d)(F:BoundedContinuousFunction ((Fin m × Fin 4)→ℝ) ℝ)(H:ℕ→UniformEnsemble d N→ℂ)(hH:∀n,Measurable (H n))(C:ℝ)(hC:∀n ω,‖H n ω‖≤C):
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let σ:=Vu.DefectActualMicroscopicTransfer.densityZero d
 Tendsto (fun n=>(∫ ω,D.windowCountWeight n 0 σ R m (H n) ω*
      (↑(∫ x,F x ∂D.twoEdgeLaw n ω
        (D.paddedWindowSelection n ω 0 σ (-R) R (fun _=>D.bulkPaddingIndex 0 m n)) leaf):ℂ) ∂P)-
      (∫ ω,D.windowCountWeight n 0 σ R m (H n) ω ∂P)*
        (↑(∫ x,F x ∂finiteMarkLaw 0 m):ℂ)) atTop (𝓝 0):=by
 intro D P σ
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
 have hh:=D.BS_window_count_factorization_of_bulk_entropy hm P hU {0} BS HC J hJ hbulk c hc.2.1 hc.2.2.2.1 hc.2.2.2.2 HL
    0 σ R gap (Vu.DefectActualMicroscopicTransfer.densityZero_pos _ hd) (Set.mem_singleton _) hgap hw leaf F H hH C hC
 simpa only [zero_div] using hh
abbrev Base (m:ℕ):=WindowData m × (ℂ × ℂ)
abbrev Labels (m:ℕ):=(Fin m × Fin 4)→ℝ
abbrev Obs (m:ℕ):=Base m × Labels m
variable {d m:ℕ}{N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω]
open GeneralizedBulk.External GeneralizedBulk.External.RegularSpectralData
variable (D:RegularSpectralData d N Ω)
def key (n:ℕ)(σ R:ℝ)(J:Ω→ℂ × ℂ)(ω:Ω):Base m:=(windowData m (-R) R (D.microscopicCountingState n ω 0 σ 0),J ω)
theorem mkey (n:ℕ)(σ R:ℝ)(J:Ω→ℂ × ℂ)(hJ:Measurable J):Measurable (key (m:=m) D n σ R J):=
 ((measurable_windowData m (-R) R).comp (D.measurable_microscopicCountingState n 0 σ 0)).prodMk hJ
def sampled (n:ℕ)(σ R:ℝ)(J:Ω→ℂ × ℂ)(a:Ω→Fin m→Fin (N n))(z:Ω × ProposalSample (N n) d):Obs m:=
 (key D n σ R J z.1,(D.windowMarkSample n 0 σ 0 R a z).2)
def law (P:Measure Ω)(n:ℕ)(σ R:ℝ)(J:Ω→ℂ × ℂ)(a:Ω→Fin m→Fin (N n)):Measure (Obs m):=
 (P.prod (uniformOrientedProposals (N n) d)).map (sampled D n σ R J a)
theorem sample_meas(n:ℕ)(σ R:ℝ)(J:Ω→ℂ × ℂ)(hJ:Measurable J)(a:Ω→Fin m→Fin (N n))(ha:∀i,Measurable (fun ω=>a ω i)):
 Measurable (sampled D n σ R J a):=
 ((mkey D n σ R J hJ).comp measurable_fst).prodMk ((D.measurable_windowMarkSample n 0 σ 0 R a ha).snd)
theorem first (P:Measure Ω)[IsProbabilityMeasure P](hd:0<d)(n:ℕ)(σ R:ℝ)(J:Ω→ℂ × ℂ)(hJ:Measurable J)
 (a:Ω→Fin m→Fin (N n))(ha:∀i,Measurable (fun ω=>a ω i)):
 (law D P n σ R J a).map Prod.fst=P.map (key (m:=m) D n σ R J):=by
 letI:=uniformOrientedProposals_isProbability (N n) d (D.size_pos n) hd
 rw [law,Measure.map_map measurable_fst (sample_meas D n σ R J hJ a ha)]
 change Measure.map ((key D n σ R J) ∘ Prod.fst) (P.prod (uniformOrientedProposals (N n) d))=_
 rw [←Measure.map_map (mkey D n σ R J hJ) measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
theorem tensor (P:Measure Ω)[IsProbabilityMeasure P](hd:0<d)(n:ℕ)(σ R:ℝ)(J:Ω→ℂ × ℂ)(hJ:Measurable J)
 (a:Ω→Fin m→Fin (N n))(ha:∀i,Measurable (fun ω=>a ω i))(leaf:Fin d)(G:Base m →ᵇ ℝ)(F:Labels m →ᵇ ℝ):
 (∫z,G z.1*F z.2 ∂law D P n σ R J a)=∫ω,G (key D n σ R J ω)*(∫x,F x ∂D.twoEdgeLaw n ω (a ω) leaf) ∂P:=by
 letI:=uniformOrientedProposals_isProbability (N n) d (D.size_pos n) hd
 have hm:=sample_meas D n σ R J hJ a ha
 letI:IsProbabilityMeasure (law D P n σ R J a):=isProbabilityMeasure_map hm.aemeasurable
 let T:Obs m →ᵇ ℝ:=G.compContinuous ⟨Prod.fst,continuous_fst⟩*F.compContinuous ⟨Prod.snd,continuous_snd⟩
 have hi:Integrable (fun z=>T (sampled D n σ R J a z)) (P.prod (uniformOrientedProposals (N n) d)):=
   (T.integrable (law D P n σ R J a)).comp_measurable hm
 change (∫z,T z ∂law D P n σ R J a)=_
 rw [law,integral_map hm.aemeasurable T.continuous.measurable.aestronglyMeasurable,integral_prod _ hi]
 apply integral_congr_ae;filter_upwards with ω
 change (∫t,G (key D n σ R J ω)*F (D.proposalMark n ω (fun i=>D.eigenvector n ω (a ω i)) t) ∂uniformOrientedProposals (N n) d)=_
 rw [integral_const_mul,D.twoEdgeLaw_eq_proposalMarkLaw n ω (a ω) leaf,proposalMarkLaw,
    integral_map (measurable_of_finite _).aemeasurable F.continuous.measurable.aestronglyMeasurable]
#print axioms tensor
end Vu.DefectActualSignedStableProduct
