import scripts.DefectActualSignedStratumConvergence
/-! The actual remaining empty-window stratum for the two jointly retained graph marks. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open GeneralizedBulk.Analysis GeneralizedBulk.Counting GeneralizedBulk.Gaussian GeneralizedBulk.External
open GeneralizedBulk.External.RegularSpectralData Vu.DefectActualSignedStratumConvergence
open scoped Topology BigOperators Classical BoundedContinuousFunction
namespace Vu.DefectActualSignedZeroStratum
set_option maxHeartbeats 1200000
private theorem zeroMarkLaw_dirac (p : ℝ) : finiteMarkLaw p 0=Measure.dirac (default : (Fin 0 × Fin 4) → ℝ) := by
  apply Measure.ext
  intro A hA
  by_cases hmem : (default : (Fin 0 × Fin 4) → ℝ) ∈ A
  · have heq : A=univ := eq_univ_of_forall (fun x => by simpa only [Subsingleton.elim x default] using hmem)
    simp [heq]
  · have heq : A=∅ := eq_empty_iff_forall_not_mem.mpr (fun x hx => hmem (by simpa only [Subsingleton.elim x default] using hx))
    simp [heq]

theorem actual {d:ℕ}(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (J:ℕ→UniformEnsemble d N→ℂ × ℂ)(hJ:∀n,Measurable (J n))
 (r:ℕ→ℕ)(R:ℝ)(ρ:Measure C.B)[IsProbabilityMeasure ρ]:
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let σ:=Vu.DefectActualMicroscopicTransfer.densityZero d
 let S:=fun n (ω:UniformEnsemble d N)=>(D.microscopicCountingState n ω 0 σ 0,J n ω)
 let sel:=fun n=>Vu.DefectActualSignedWindowLimit.sel D 0 n σ R
 let μ:=fun n=>Vu.DefectActualSignedStableProduct.law D P n σ R (J n) (sel n)
 let A:Set (C.WinBase 0):={x|x.1.2.1=0}
 WeakLawConverges (fun n=>P.map (S (r n))) ρ →
 (∀ᵐ x ∂ρ,x.1.val.1.measure {-R}=0 ∧ x.1.val.1.measure {R}=0) →
 WeakLawConverges (fun n=>(μ (r n)).restrict (Prod.fst ⁻¹' A))
   (((ρ.map (win 0 R)).restrict A).prod (finiteMarkLaw 0 0)):=by
 intro D P σ S sel μ A hbase hb
 letI:PolishSpace AnchoredCountingState:=isClosed_validAnchoredCountingState.polishSpace
 letI:MetricSpace AnchoredCountingState:=TopologicalSpace.metrizableSpaceMetric AnchoredCountingState
 have hS(n):Measurable (S n):=(D.measurable_microscopicCountingState n 0 σ 0).prodMk (hJ n)
 have hsel(n i):Measurable (fun ω=>sel n ω i):=
   D.measurable_paddedWindowSelection n 0 σ (-R) R (fun _=>D.bulkPaddingIndex 0 0 n) (fun i=>D.measurable_bulkPaddingIndex 0 0 n i) i
 have hA:MeasurableSet (Prod.fst ⁻¹' A:Set (C.O 0)):=
   (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))) (measurableSet_singleton 0)
 let g0:C.WinBase 0→C.O 0:=fun y=>(y,default)
 have hg0:Continuous g0:=continuous_id.prodMk continuous_const
 let η:=fun n=>(P.map (S (r n))).map (win 0 R)
 let ξ:=ρ.map (win 0 R)
 letI:∀n,IsProbabilityMeasure (P.map (S (r n))):=fun n=>isProbabilityMeasure_map (hS _).aemeasurable
 have hη:WeakLawConverges η ξ:=by
   apply weakLaw_map_of_ae_continuous _ _ hbase _ (mwin 0 R)
   filter_upwards [hb] with x hx
   have h:ContinuousAt (fun y:C.B=>windowData 0 (-R) R y.1) x:=(continuousAt_windowData 0 (-R) R x.1 hx.1 hx.2).comp (f:=fun y:C.B=>y.1) (x:=x) continuous_fst.continuousAt
   exact h.prodMk continuous_snd.continuousAt
 have hμ(n): μ (r n)=(η n).map g0:=by
   letI:IsProbabilityMeasure (uniformOrientedProposals (N (r n)) d):=uniformOrientedProposals_isProbability _ _ (hn _) (by omega)
   letI:IsProbabilityMeasure (μ (r n)):=isProbabilityMeasure_map (Vu.DefectActualSignedStableProduct.sample_meas D _ σ R (J _) (hJ _) (sel _) (hsel _)).aemeasurable
   have hid:(μ (r n))=((μ (r n)).map Prod.fst).map g0:=by
     rw [Measure.map_map hg0.measurable measurable_fst]
     have he:g0 ∘ Prod.fst=id (α:=C.O 0):=by funext z;exact Prod.ext rfl (Subsingleton.elim _ _)
     rw [he,Measure.map_id]
   refine hid.trans ?_
   apply congrArg (Measure.map g0)
   have he:=Vu.DefectActualSignedStableProduct.first D P (by omega) (r n) σ R (J (r n)) (hJ (r n)) (sel (r n)) (hsel (r n))
   exact he.trans (by rw [show η n=(P.map (S (r n))).map (win 0 R) by rfl,Measure.map_map (mwin 0 R) (hS _)];rfl)
 have htg:ξ.prod (finiteMarkLaw 0 0)=ξ.map g0:=by rw [zeroMarkLaw_dirac,Measure.prod_dirac]
 have hweak:WeakLawConverges (fun n=>μ (r n)) (ξ.prod (finiteMarkLaw 0 0)):=by simpa only [hμ,htg] using weakLaw_map η ξ hη g0 hg0
 have htarget:(ξ.prod (finiteMarkLaw 0 0)).restrict (Prod.fst ⁻¹' A)=(ξ.restrict A).prod (finiteMarkLaw 0 0):=by
   have he:(Prod.fst ⁻¹' A:Set (C.O 0))=A ×ˢ univ:=by ext y;simp
   rw [he,Measure.restrict_prod_eq_prod_univ]
 intro Ψ
 let g:=Vu.DefectActualSignedWindowLimit.chi 0
 let T:C.O 0 →ᵇ ℝ:=g.compContinuous ⟨Prod.fst,continuous_fst⟩*Ψ
 have hweight(κ:Measure (C.O 0)):(∫x,T x ∂κ)=∫x,Ψ x ∂κ.restrict (Prod.fst ⁻¹' A):=by
   rw [←integral_indicator hA];apply integral_congr_ae;filter_upwards with x
   change (if x.1.1.2.1=0 then (1:ℝ) else 0)*Ψ x=(Prod.fst ⁻¹' A).indicator (fun x=>Ψ x) x
   by_cases hx:x.1.1.2.1=0 <;> simp [A,hx,Set.indicator]
 have hh:=hweak T
 simpa only [hweight,htarget,ξ] using hh
#print axioms actual
end Vu.DefectActualSignedZeroStratum
