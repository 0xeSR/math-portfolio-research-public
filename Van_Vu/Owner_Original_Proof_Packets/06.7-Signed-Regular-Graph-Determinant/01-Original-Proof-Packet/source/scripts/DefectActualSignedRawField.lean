import scripts.DefectActualSignedCenteredField
import GeneralizedBulk.Graph.RawFieldMeanConvergence
/-! Actual microscopic raw adjacency resolvent matrices over a graph-marked
base. The finite proposal mean is calibrated back into the conditional
Gaussian centered field, without making either graph tag independent. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open GeneralizedBulk.Analysis GeneralizedBulk.Counting GeneralizedBulk.Gaussian GeneralizedBulk.External
open GeneralizedBulk.External.RegularSpectralData Vu.DefectActualSignedStratumConvergence
open Vu.DefectSignedMarkedWindowKernel Vu.DefectSignedMarkedWindowSource
open scoped Topology BigOperators Classical
open Vu.DefectActualSignedWindowField
namespace Vu.DefectActualSignedRawField
open GeneralizedSwitching Exterior
set_option maxHeartbeats 1700000
variable {S I V:Type*}[MeasurableSpace S][Countable I][Fintype V]
def readd (p:Parameters)(w:V→GraphNonreal)(z:C.B × (V→EndpointMatrix)):C.B × (V→EndpointMatrix):=
 (z.1,fun v=>Marked.mean p id (w v).val z.1.1+z.2 v)
omit [Fintype V] in
theorem creadd(p:Parameters)(w:V→GraphNonreal):Continuous (readd p w):=by
 apply continuous_fst.prodMk;apply continuous_pi;intro v
 have hc:Continuous (fun s:AnchoredCountingState=>Marked.mean p id (w v).val s):=(continuous_calibratedMean p).comp (continuous_anchoredNevanlinna (w v).property)
 exact (hc.comp (continuous_fst.comp continuous_fst)).add ((continuous_apply v).comp continuous_snd)
def raw {d:ℕ}{N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω](D:RegularSpectralData d N Ω)(n:ℕ)(p:Parameters)(J:Ω→ℂ × ℂ)(w:V→GraphNonreal)(z:Ω × ProposalSample (N n) d):C.B × (V→EndpointMatrix):=
 ((D.microscopicCountingState n z.1 0 p.scale 0,J z.1),fun v=>D.microscopicRawMatrix n 0 p (w v) z)
omit [Fintype V] in
theorem mraw {d:ℕ}{N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω](D:RegularSpectralData d N Ω)(n:ℕ)(p:Parameters)(J:Ω→ℂ × ℂ)(hJ:Measurable J)(w:V→GraphNonreal):Measurable (raw D n p J w):=
 (((D.measurable_microscopicCountingState n 0 p.scale 0).prodMk hJ).comp measurable_fst).prodMk (measurable_pi_lambda _ (fun v=>D.measurable_microscopicRawMatrix n 0 p (w v)))
theorem actual {d:ℕ}(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (J:ℕ→UniformEnsemble d N→ℂ × ℂ)(hJ:∀n,Measurable (J n))(K:ℝ)(hK:∀n x,‖J n x‖≤K)
 (r:ℕ→ℕ)(hr:StrictMono r)(leaf:Fin d)(w:V→GraphNonreal)
 (π:Measure S)[IsProbabilityMeasure π](X:S→PresentedState I)(hX:Measurable X)(hm:Integrable (fun s=>‖(X s).scalar.val.2‖) π)(Jlim:S→ℂ × ℂ)(hJlim:Measurable Jlim):
 let p:=p0 d hd
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let B:=fun s:S=>((X s).scalar,Jlim s)
 let ρ:=π.map B
 WeakLawConverges (fun n=>P.map (fun ω=>(D.microscopicCountingState (r n) ω 0 p.scale 0,J (r n) ω))) ρ →
 WeakLawConverges (fun n=>(P.prod (uniformOrientedProposals (N (r n)) d)).map (raw D (r n) p (J (r n)) w))
   ((π.prod (iidLaw (markLaw p.p) I)).map (fun z=>(B z.1,fun v=>Marked.mean p id (w v).val (X z.1).scalar+constructedField π X hX hm p ((w v).val,false) z))):=by
 intro p D P B ρ hbase
 letI:PolishSpace AnchoredCountingState:=isClosed_validAnchoredCountingState.polishSpace
 letI:MetricSpace AnchoredCountingState:=TopologicalSpace.metrizableSpaceMetric AnchoredCountingState
 let Pn:=fun n=>P.prod (uniformOrientedProposals (N (r n)) d)
 let Q:=π.prod (iidLaw (markLaw p.p) I)
 letI:∀n,IsProbabilityMeasure (uniformOrientedProposals (N (r n)) d):=fun n=>uniformOrientedProposals_isProbability _ _ (hn _) (by omega)
 letI:∀n,IsProbabilityMeasure (Pn n):=fun n=>inferInstance
 letI:IsProbabilityMeasure Q:=by dsimp [Q];infer_instance
 have hB:Measurable B:=(PresentedState.measurable_scalar.comp hX).prodMk hJlim
 letI:IsProbabilityMeasure ρ:=isProbabilityMeasure_map hB.aemeasurable
 let ν:=ρ.map Prod.fst
 letI:IsProbabilityMeasure ν:=isProbabilityMeasure_map measurable_fst.aemeasurable
 have hc:p.center=0:=by simp only [p,p0,Parameters.regular_center,mul_zero,neg_zero,zero_div]
 have hscalar:WeakLawConverges (fun n=>P.map (fun ω=>D.microscopicCountingState (r n) ω 0 p.scale p.center)) ν:=by
   rw [hc];have h:=weakLaw_map _ _ hbase Prod.fst continuous_fst
   have he(n):(P.map (fun ω=>(D.microscopicCountingState (r n) ω 0 p.scale 0,J (r n) ω))).map Prod.fst=P.map (fun ω=>D.microscopicCountingState (r n) ω 0 p.scale 0):=by rw [Measure.map_map measurable_fst ((D.measurable_microscopicCountingState _ _ _ _).prodMk (hJ (r n)))];rfl
   simpa only [he] using h
 let cN:=fun n=>Vu.DefectActualSignedCenteredField.raw D (r n) p (J (r n)) w
 let cT:=fun (z:S × (I→Fin 4→ℝ))=>(B z.1,fun v=>constructedField π X hX hm p ((w v).val,false) z)
 have mN(n):Measurable (cN n):=Vu.DefectActualSignedCenteredField.mraw D _ _ _ (hJ _) w
 have mT:Measurable cT:=(hB.comp measurable_fst).prodMk (measurable_pi_lambda _ (fun v=>measurable_constructedField π X hX hm p _))
 have hcent:WeakLawConverges (fun n=>(Pn n).map (cN n)) (Q.map cT):=Vu.DefectActualSignedCenteredField.actual hd N hn hi J hJ K hK r hr leaf w π X hX hm Jlim hJlim hbase
 let F:C.B × (V→EndpointMatrix) ≃ₜ C.B × (FieldCoordinate V→ℂ):=(Homeomorph.refl C.B).prodCongr (matrixFamilyCoordinates V)
 have hF:Measurable F:=F.continuous_toFun.measurable
 let m:=readd p w
 have hM:Continuous m:=creadd p w
 let C:=fun n=>m ∘ cN n
 let RN:=fun n=>F ∘ raw D (r n) p (J (r n)) w
 let XR:=fun (_:ℕ) n=>F ∘ C n
 let Y:=F ∘ m ∘ cT
 have hf:WeakLawConverges (fun n=>(Pn n).map (XR 0 n)) (Q.map Y):=by
   have h:=weakLaw_map _ _ hcent (F ∘ m) (F.continuous_toFun.comp hM)
   simpa only [Measure.map_map (hF.comp hM.measurable) (mN _),Measure.map_map (hF.comp hM.measurable) mT] using h
 have hpre:∀i:FieldCoordinate V,∀ε δ:ℝ,0<ε→0<δ→∃k₀:ℕ,∀k:ℕ,k₀≤k→∀ᶠ n in atTop,(Pn n).real {z|ε<dist ((RN n z).2 i) ((XR k n z).2 i)}≤δ:=by
    rintro ⟨v,i,j⟩ ε δ hε hδ
    have hp := D.microscopic_proposalMean_calibration_probability P 0 (by exact_mod_cast hd) (Vu.DefectActualSignedFieldTruncation.centralBulk d hd) r hr ν hscalar (w v) ε hε
    refine ⟨0,fun k _ => ?_⟩
    filter_upwards [(tendsto_order.mp hp).2 δ hδ] with n hn
    let error := fun ω => entryEnvelope (D.proposalMean (r n) ω
      (microscopicParameter (N (r n)) (D.size_pos (r n)) 0 p.scale p.scale_pos (w v)).val-
      Marked.mean p (fun ω => D.microscopicCountingState (r n) ω 0 p.scale p.center) (w v).val ω)
    have hbound (z : UniformEnsemble d N × ProposalSample (N (r n)) d) : dist ((RN n z).2 (v,i,j)) ((XR k n z).2 (v,i,j)) ≤ error z.1 := by
      rw [dist_eq_norm]
      change ‖D.microscopicRawMatrix (r n) 0 p (w v) z i j-(C n z).2 v i j‖ ≤ error z.1
      have heq : D.microscopicRawMatrix (r n) 0 p (w v) z i j-(C n z).2 v i j =
          (D.proposalMean (r n) z.1
            (microscopicParameter (N (r n)) (D.size_pos (r n)) 0 p.scale p.scale_pos (w v)).val-
            Marked.mean p (fun ω => D.microscopicCountingState (r n) ω 0 p.scale p.center) (w v).val z.1) i j := by
        rw [hc]
        dsimp [microscopicRawMatrix,C,m,readd,cN,Vu.DefectActualSignedCenteredField.raw,microscopicCenteredMatrix,Matrix.sub_apply,Matrix.add_apply,Marked.mean]
        ring
      rw [heq]
      exact entryEnvelope_bound _ i j
    have hsub : {z | ε < dist ((RN n z).2 (v,i,j)) ((XR k n z).2 (v,i,j))} ⊆ {ω | ε < error ω} ×ˢ Set.univ :=
      fun z hz => ⟨hz.trans_le (hbound z),Set.mem_univ _⟩
    have hevent : (Pn n).real ({ω | ε < error ω} ×ˢ Set.univ)=P.real {ω | ε < error ω} := by
      rw [measureReal_def,Measure.prod_prod]
      simp only [measure_univ,mul_one,measureReal_def]
    exact (measureReal_mono hsub).trans (hevent ▸ hn.le)
 have ht:∀i:FieldCoordinate V,∀ε δ:ℝ,0<ε→0<δ→∀ᶠ k:ℕ in atTop,Q.real {z|ε<dist ((Y z).2 i) ((Y z).2 i)}≤δ:=by
   intro i ε δ hε hδ;exact Eventually.of_forall (fun _=>by simp only [dist_self,show ¬ ε < 0 by linarith,Set.setOf_false,measureReal_empty];exact hδ.le)
 have hN(n):Measurable (RN n):=hF.comp (mraw D _ p _ (hJ _) w)
 have hR(k n):Measurable (XR k n):=hF.comp (hM.measurable.comp (mN n))
 have hY:Measurable Y:=hF.comp (hM.measurable.comp mT)
 have h:=weakLaw_of_state_coordinate_truncations Pn Q RN XR (fun _=>Y) Y hN hR (fun _=>hY) hY (fun _ _ _=>rfl) (fun _ _=>rfl) (fun _=>hf) hpre ht
 have hh:=weakLaw_map _ _ h F.symm F.symm.continuous_toFun
 have mfi:Measurable F.symm:=F.symm.continuous_toFun.measurable
 have hl(n):((Pn n).map (RN n)).map F.symm=(Pn n).map (raw D (r n) p (J (r n)) w):=by rw [Measure.map_map mfi (hN n)];congr 1
 have hr':(Q.map Y).map F.symm=Q.map (m ∘ cT):=by rw [Measure.map_map mfi hY];congr 1
 simpa only [hl,hr'] using hh
#print axioms actual
end Vu.DefectActualSignedRawField
