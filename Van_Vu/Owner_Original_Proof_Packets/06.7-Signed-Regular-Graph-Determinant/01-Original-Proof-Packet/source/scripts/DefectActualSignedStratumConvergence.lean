import scripts.DefectActualSignedMarkedCompactness
import GeneralizedBulk.Analysis.SubsequenceIdentification
/-! Stable weak convergence of the actual retained-count marked-window law,
not just its identification assuming joint convergence. Only weak convergence
of the two-mark-plus-anchored scalar subsequence and its continuity radius
are needed. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open GeneralizedBulk.Analysis GeneralizedBulk.Counting GeneralizedBulk.Gaussian GeneralizedBulk.External
open GeneralizedBulk.External.RegularSpectralData
open scoped Topology BigOperators Classical BoundedContinuousFunction
namespace Vu.DefectActualSignedStratumConvergence
namespace C
abbrev B:=Vu.DefectActualSignedMarkedCompactness.Base
abbrev F (m:ℕ):=Vu.DefectActualSignedMarkedCompactness.Full (Fin m × Fin 4)
abbrev WinBase (m:ℕ):=Vu.DefectActualSignedStableProduct.Base m
abbrev O (m:ℕ):=Vu.DefectActualSignedStableProduct.Obs m
end C
def win(m:ℕ)(R:ℝ)(x:C.B):C.WinBase m:=(windowData m (-R) R x.1,x.2)
def winX(m:ℕ)(R:ℝ)(x:C.F m):C.O m:=(win m R x.1,x.2)
theorem mwin(m:ℕ)(R:ℝ):Measurable (win m R):=((measurable_windowData m (-R) R).comp measurable_fst).prodMk measurable_snd
theorem mwinX(m:ℕ)(R:ℝ):Measurable (winX m R):=((mwin m R).comp measurable_fst).prodMk measurable_snd
set_option maxHeartbeats 1900000
theorem actual {d m:ℕ}(hd:3≤d)(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (J:ℕ→UniformEnsemble d N→ℂ × ℂ)(hJ:∀n,Measurable (J n))(C0:ℝ)(hC:∀n x,‖J n x‖≤C0)
 (r:ℕ→ℕ)(hr:StrictMono r)(R:ℝ)(leaf:Fin d)(ρ:Measure C.B)[IsProbabilityMeasure ρ]:
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let σ:=Vu.DefectActualMicroscopicTransfer.densityZero d
 let S:=fun n (ω:UniformEnsemble d N)=>(D.microscopicCountingState n ω 0 σ 0,J n ω)
 let sel:=fun n=>Vu.DefectActualSignedWindowLimit.sel D m n σ R
 let μ:=fun n=>Vu.DefectActualSignedStableProduct.law D P n σ R (J n) (sel n)
 let A:Set (C.WinBase m):={x|x.1.2.1=m}
 WeakLawConverges (fun n=>P.map (S (r n))) ρ →
 (∀ᵐ x ∂ρ,x.1.val.1.measure {-R}=0 ∧ x.1.val.1.measure {R}=0) →
 WeakLawConverges (fun n=>(μ (r n)).restrict (Prod.fst ⁻¹' A))
   (((ρ.map (win m R)).restrict A).prod (finiteMarkLaw 0 m)):=by
 intro D P σ S sel μ A hbase hb
 letI:PolishSpace AnchoredCountingState:=isClosed_validAnchoredCountingState.polishSpace
 letI:MetricSpace AnchoredCountingState:=TopologicalSpace.metrizableSpaceMetric AnchoredCountingState
 have hS(n):Measurable (S n):=(D.measurable_microscopicCountingState n 0 σ 0).prodMk (hJ n)
 have hsel(n i):Measurable (fun ω=>sel n ω i):=
   D.measurable_paddedWindowSelection n 0 σ (-R) R (fun _=>D.bulkPaddingIndex 0 m n) (fun i=>D.measurable_bulkPaddingIndex 0 m n i) i
 have hA:MeasurableSet (Prod.fst ⁻¹' A:Set (C.O m)):=
   (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))) (measurableSet_singleton m)
 apply weakLaw_of_subsequence_identification
 intro q hq
 let k:=r ∘ q
 obtain ⟨ξ,t,ht,hw⟩:=Vu.DefectActualSignedMarkedCompactness.actual hd hm N hn hi J hJ C0 hC k R
 let h:=k ∘ t
 let PN:=fun n=>P.prod (uniformOrientedProposals (N (h n)) d)
 letI:∀n,IsProbabilityMeasure (uniformOrientedProposals (N (h n)) d):=fun n=>uniformOrientedProposals_isProbability _ _ (hn _) (by omega)
 letI:∀n,IsProbabilityMeasure (PN n):=fun n=>inferInstance
 let V:=fun n (z:UniformEnsemble d N × ProposalSample (N (h n)) d)=>(S (h n) z.1,D.selectedProposalMarks (h n) (sel (h n)) z)
 have hV(n):Measurable (V n):=((hS _).comp measurable_fst).prodMk (D.measurable_selectedProposalMarks _ _ (hsel _))
 let muN:=fun n=>(PN n).map (V n)
 letI:∀n,IsProbabilityMeasure (muN n):=fun n=>isProbabilityMeasure_map (hV n).aemeasurable
 have hweak:WeakLawConverges muN (ξ:Measure (C.F m)):=hw
 have hfirst(n):(muN n).map Prod.fst=P.map (S (h n)):=by
   rw [show muN n=(PN n).map (V n) by rfl,Measure.map_map measurable_fst (hV n)]
   exact product_scalar_map P _ _ (hS (h n))
 have hf:WeakLawConverges (fun n=>(muN n).map Prod.fst) ρ:=by
   intro G;simpa only [hfirst,h,k,Function.comp_def] using (hbase G).comp (hq.comp ht).tendsto_atTop
 have hξ:(ξ:Measure (C.F m)).map Prod.fst=ρ:=weak_limit_marginal_eq _ _ hweak Prod.fst continuous_fst ρ hf
 have hb':∀ᵐ x ∂(ξ:Measure (C.F m)),x.1.1.val.1.measure {-R}=0 ∧ x.1.1.val.1.measure {R}=0:=
   ae_of_ae_map measurable_fst.aemeasurable (by rw [hξ];exact hb)
 have hcont:∀ᵐ x ∂(ξ:Measure (C.F m)),ContinuousAt (winX m R) x:=by
   filter_upwards [hb'] with x hx
   have h1:ContinuousAt (fun y:C.F m=>y.1.1) x:=continuous_fst.continuousAt.comp continuous_fst.continuousAt
   have h2:ContinuousAt (fun y:C.F m=>y.1.2) x:=continuous_snd.continuousAt.comp continuous_fst.continuousAt
   have hw':ContinuousAt (fun y:C.F m=>windowData m (-R) R y.1.1) x:=(continuousAt_windowData m (-R) R x.1.1 hx.1 hx.2).comp (f:=fun y:C.F m=>y.1.1) (x:=x) h1
   exact (hw'.prodMk h2).prodMk (show ContinuousAt (fun y:C.F m=>y.2) x from continuous_snd.continuousAt)
 let ζ:Measure (C.O m):=(ξ:Measure (C.F m)).map (winX m R)
 letI:IsProbabilityMeasure ζ:=isProbabilityMeasure_map (mwinX m R).aemeasurable
 have he(n):(muN n).map (winX m R)=μ (h n):=by
   rw [show muN n=(PN n).map (V n) by rfl,Measure.map_map (mwinX m R) (hV n)];rfl
 have hζ:WeakLawConverges (μ ∘ h) ζ:=by
   intro G
   simpa only [he,Function.comp_def] using (weakLaw_map_of_ae_continuous muN _ hweak (winX m R) (mwinX m R) hcont G)
 have hζf:ζ.map Prod.fst=ρ.map (win m R):=by
   rw [show ζ=(ξ:Measure (C.F m)).map (winX m R) by rfl,←hξ,Measure.map_map measurable_fst (mwinX m R),Measure.map_map (mwin m R) measurable_fst];rfl
 have hrestrict:=Vu.DefectActualSignedWindowLimit.actual hd hm N hn hi R leaf J hJ h (hr.comp (hq.comp ht)) ζ hζ
 change ζ.restrict (Prod.fst ⁻¹' A)=((ζ.map Prod.fst).restrict A).prod (finiteMarkLaw 0 m) at hrestrict
 rw [hζf] at hrestrict
 refine ⟨t,ht,?_⟩
 intro Ψ
 let g:=Vu.DefectActualSignedWindowLimit.chi m
 let T:C.O m →ᵇ ℝ:=g.compContinuous ⟨Prod.fst,continuous_fst⟩*Ψ
 have hweight(κ:Measure (C.O m)):(∫x,T x ∂κ)=∫x,Ψ x ∂κ.restrict (Prod.fst ⁻¹' A):=by
   rw [←integral_indicator hA];apply integral_congr_ae;filter_upwards with x
   change (if x.1.1.2.1=m then (1:ℝ) else 0)*Ψ x=(Prod.fst ⁻¹' A).indicator (fun x=>Ψ x) x
   by_cases hx:x.1.1.2.1=m <;> simp [A,hx,Set.indicator]
 have hh:=hζ T
 rw [hweight,hrestrict] at hh
 simpa only [Function.comp_def,hweight,h,k] using hh
#print axioms actual
end Vu.DefectActualSignedStratumConvergence
