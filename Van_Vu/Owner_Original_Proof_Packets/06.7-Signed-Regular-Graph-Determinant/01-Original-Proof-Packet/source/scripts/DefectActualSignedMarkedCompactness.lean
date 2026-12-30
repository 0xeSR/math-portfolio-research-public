import scripts.DefectActualSignedWindowLimit
import scripts.DefectActualSignedFieldTruncation
import GeneralizedBulk.Graph.WindowMarkCompactness
/-! Every actual uniform-graph sequence with two bounded graph marks admits
a joint anchored/marked/eigenvector weak subsequence. No independence of
the graph marks and the configuration is used or assumed. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open GeneralizedBulk.Analysis GeneralizedBulk.Counting GeneralizedBulk.Gaussian GeneralizedBulk.External
open GeneralizedBulk.External.RegularSpectralData
open scoped Topology ENNReal BigOperators Classical
namespace Vu.DefectActualSignedMarkedCompactness
set_option maxHeartbeats 2200000
abbrev Base:=AnchoredCountingState × (ℂ × ℂ)
abbrev Full (ι:Type*):=Base × (ι→ℝ)
def enc {ι:Type*}(z:Full ι):=
 ((jointCountingCompactification z.1.1.val,(complexCompactification z.1.2.1,complexCompactification z.1.2.2)),finiteRealCompactification z.2)
theorem sub {ι:Type*}[Fintype ι]{Ω:ℕ→Type*}[∀n,MeasurableSpace (Ω n)]
 (P:∀n,Measure (Ω n))[∀n,IsProbabilityMeasure (P n)]
 (S:∀n,Ω n→AnchoredCountingState)(J:∀n,Ω n→ℂ × ℂ)(X:∀n,Ω n→ι→ℝ)
 (hs:∀n,Measurable (S n))(hj:∀n,Measurable (J n))(hx:∀n,Measurable (X n))
 (hsT:IsTightMeasureSet (range (fun n=>(P n).map (S n))))(C:ℝ)(hC:∀n x,‖J n x‖≤C)
 (hi:∀n,Integrable (fun x=>‖X n x‖^2) (P n))(M:ℝ)(hM:∀n,(∫ x,‖X n x‖^2 ∂P n)≤M):
 ∃(ρ:ProbabilityMeasure (Full ι))(t:ℕ→ℕ),StrictMono t ∧
 WeakLawConverges (fun n=>(P (t n)).map (fun x=>((S (t n) x,J (t n) x),X (t n) x))) ρ:=by
 letI:PolishSpace AnchoredCountingState:=isClosed_validAnchoredCountingState.polishSpace
 let B:=fun n (x:Ω n)=>(S n x,J n x)
 let F:=fun n (x:Ω n)=>(B n x,X n x)
 have hB(n):Measurable (B n):=(hs n).prodMk (hj n)
 have hF(n):Measurable (F n):=(hB n).prodMk (hx n)
 let μ:=fun n=> ((P n).map (F n))
 let μB:=fun n=>(P n).map (B n)
 let μX:=fun n=>(P n).map (X n)
 let μJ:=fun n=>(P n).map (J n)
 haveI(n:ℕ):IsProbabilityMeasure (μX n):=isProbabilityMeasure_map (hx n).aemeasurable
 have hJT:IsTightMeasureSet (range μJ):=by
   rw [IsTightMeasureSet_iff_exists_isCompact_measure_compl_le]
   intro ε hε
   refine ⟨Metric.closedBall 0 C,isCompact_closedBall _ _,?_⟩
   rintro _ ⟨n,rfl⟩
   rw [show μJ n=(P n).map (J n) by rfl,Measure.map_apply (hj n) Metric.isClosed_closedBall.measurableSet.compl]
   have he:(J n) ⁻¹' (Metric.closedBall (0:ℂ × ℂ) C)ᶜ=∅:=by
     ext x;simp [Metric.mem_closedBall,dist_zero_right,hC n x]
   rw [he,measure_empty];exact zero_le _
 have hbt:IsTightMeasureSet (range μB):=by
   apply isTightMeasureSet_of_tight_marginals
   · simpa only [μB,Measure.map_map measurable_fst (hB _),B,Function.comp_def] using hsT
   · simpa only [μB,Measure.map_map measurable_snd (hB _),μJ,B,Function.comp_def] using hJT
 have hxt:IsTightMeasureSet (range μX):=by
   refine isTightMeasureSet_of_uniform_norm_second μX ?_ M ?_
   · intro n;exact (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable (hx n).aemeasurable).mpr (hi n)
   · intro n;simpa only [μX,integral_map (hx n).aemeasurable (continuous_norm.pow 2).aestronglyMeasurable] using hM n
 have ht:IsTightMeasureSet (range μ):=by
   apply isTightMeasureSet_of_tight_marginals
   · simpa only [μ,Measure.map_map measurable_fst (hF _),μB,F,Function.comp_def] using hbt
   · simpa only [μ,Measure.map_map measurable_snd (hF _),μX,F,Function.comp_def] using hxt
 let laws:ℕ→ProbabilityMeasure (Full ι):=fun n=>⟨μ n,isProbabilityMeasure_map (hF n).aemeasurable⟩
 have he:Topology.IsEmbedding (enc (ι:=ι)):=((isEmbedding_jointCountingCompactification.comp Topology.IsEmbedding.subtypeVal).prodMap
   (isEmbedding_complexCompactification.prodMap isEmbedding_complexCompactification)).prodMap isEmbedding_finiteRealCompactification
 obtain ⟨ρ,t,ht,hweak⟩:=laws_subsequence_of_tight_compact_embedding enc he (he.continuous.measurableEmbedding he.injective) laws ht
 exact ⟨ρ,t,ht,fun G=>ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak G⟩
theorem actual {d m:ℕ}(hd:3≤d)(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,0<N n)(hN:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (J:ℕ→UniformEnsemble d N→ℂ × ℂ)(hJ:∀n,Measurable (J n))(C:ℝ)(hC:∀n x,‖J n x‖≤C)
 (r:ℕ→ℕ)(R:ℝ):
 let D:=canonicalSpectralData d N hn hN
 let P:=uniformEnsembleLaw d N
 let σ:=Vu.DefectActualMicroscopicTransfer.densityZero d
 let A:=fun n=>Vu.DefectActualSignedWindowLimit.sel D m n σ R
 ∃(ρ:ProbabilityMeasure (Full (Fin m × Fin 4)))(t:ℕ→ℕ),StrictMono t ∧
 WeakLawConverges (fun n=>(P.prod (uniformOrientedProposals (N (r (t n))) d)).map (fun z=>((D.microscopicCountingState (r (t n)) z.1 0 σ 0,J (r (t n)) z.1),D.selectedProposalMarks (r (t n)) (A (r (t n))) z))) ρ:=by
 intro D P σ A
 let σpos:=Vu.DefectActualMicroscopicTransfer.densityZero_pos d hd
 have hh:=canonicalSpectralData_uniform d N hn hN
 have ht:=D.isTight_microscopic_states_of_uniform_anchor_tails P 0 σ 0 r
  (D.anchor_cap_without_estimate_premises P hh hd 0 σ (Vu.DefectActualSignedFieldTruncation.centralBulk d hd) σpos)
 let PN:=fun n=>P.prod (uniformOrientedProposals (N (r n)) d)
 letI:∀n,IsProbabilityMeasure (uniformOrientedProposals (N (r n)) d):=fun n=>uniformOrientedProposals_isProbability _ _ (hn _) (by omega)
 letI:∀n,IsProbabilityMeasure (PN n):=fun n=>inferInstance
 let S:=fun n (z:UniformEnsemble d N × ProposalSample (N (r n)) d)=>D.microscopicCountingState (r n) z.1 0 σ 0
 have hS(n):Measurable (S n):=(D.measurable_microscopicCountingState (r n) 0 σ 0).comp measurable_fst
 have hSmarg(n):(PN n).map (S n)=P.map (fun ω=>D.microscopicCountingState (r n) ω 0 σ 0):=product_scalar_map P _ _ (D.measurable_microscopicCountingState (r n) 0 σ 0)
 have ha(n i):Measurable (fun ω=>A n ω i):=
   D.measurable_paddedWindowSelection n 0 σ (-R) R (fun _=>D.bulkPaddingIndex 0 m n) (fun i=>D.measurable_bulkPaddingIndex 0 m n i) i
 have hb(n):=D.selectedProposalMarks_second_integrable_bound (r n) hm (by omega) P (A (r n)) (ha (r n))
 exact sub PN S (fun n z=>J (r n) z.1) (fun n=>D.selectedProposalMarks (r n) (A (r n))) hS
  (fun n=>(hJ (r n)).comp measurable_fst) (fun n=>D.measurable_selectedProposalMarks (r n) _ (ha _))
  (by simpa only [hSmarg] using ht) C (fun n z=>hC _ z.1) (fun n=>(hb n).1) (4*m:ℕ) (fun n=>(hb n).2)
#print axioms sub
#print axioms actual
end Vu.DefectActualSignedMarkedCompactness
