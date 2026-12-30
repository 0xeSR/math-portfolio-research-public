import scripts.DefectActualSignedWindowField
import GeneralizedBulk.Graph.CenteredFieldConvergence
import GeneralizedBulk.Gaussian.JointWindowTruncation
/-! Untruncated physical matrix weak convergence jointly with both arbitrary
bounded graph tags and full anchored state; Gaussian labels remain conditionally
iid over the whole marked base. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open GeneralizedBulk.Analysis GeneralizedBulk.Counting GeneralizedBulk.Gaussian GeneralizedBulk.External
open GeneralizedBulk.External.RegularSpectralData Vu.DefectActualSignedStratumConvergence
open Vu.DefectSignedMarkedWindowKernel Vu.DefectSignedMarkedWindowSource
open scoped Topology BigOperators Classical
open Vu.DefectActualSignedWindowField
namespace Vu.DefectActualSignedCenteredField
set_option maxHeartbeats 1700000
variable {S I V:Type*}[MeasurableSpace S][Countable I][Fintype V]
theorem prob (P:Measure S)[IsProbabilityMeasure P](X:S→PresentedState I)(hX:Measurable X)(hm:Integrable (fun s=>‖(X s).scalar.val.2‖) P)
 (parameters:Parameters)(R:ℕ→ℝ)(hR:Tendsto R atTop atTop)(v:ℂ × Bool)(i j:Fin 4):
 ∀ε δ:ℝ,0<ε→0<δ→∀ᶠ n in atTop,(P.prod (iidLaw (markLaw parameters.p) I)).real {z|ε<‖globalWindowField X parameters (R n) v z i j-constructedField P X hX hm parameters v z i j‖}≤δ:=by
  have hEval : Measurable (fun M : EndpointMatrix => M i j) :=
    (show Continuous (fun M : EndpointMatrix => M i j) from
      (continuous_apply j).comp (continuous_apply i)).measurable
  have hdist (n : ℕ) (z : S × (I→Fin 4→ℝ)) :
      dist (globalWindowField X parameters (R n) v z i j)
        (constructedField P X hX hm parameters v z i j)^2 =
      ‖constructedField P X hX hm parameters v z i j - globalWindowField X parameters (R n) v z i j‖^2 := by
    rw [dist_eq_norm,norm_sub_rev]
  have hi (n) : Integrable (fun z => dist (globalWindowField X parameters (R n) v z i j)
      (constructedField P X hX hm parameters v z i j)^2) (P.prod (iidLaw (markLaw parameters.p) I)) := by
    simpa only [hdist] using constructedWindow_error_integrable P X hX hm parameters (R n) v i j
  have ht : Tendsto (fun n => ∫ z,dist (globalWindowField X parameters (R n) v z i j)
      (constructedField P X hX hm parameters v z i j)^2 ∂P.prod (iidLaw (markLaw parameters.p) I)) atTop (𝓝 0) := by
    simpa only [hdist] using constructedWindow_joint_second_moment_tendsto_zero P X hX hm parameters R hR v i j
  have hprob := Analysis.target_probability_of_second_tendsto_zero (P.prod (iidLaw (markLaw parameters.p) I))
    (fun n z => globalWindowField X parameters (R n) v z i j)
    (fun z => constructedField P X hX hm parameters v z i j)
    (fun n => hEval.comp (measurable_globalWindowField X hX parameters (R n) v))
    (hEval.comp (measurable_constructedField P X hX hm parameters v)) hi ht
  simpa only [dist_eq_norm] using hprob

def raw {d:ℕ}{N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω](D:RegularSpectralData d N Ω)(n:ℕ)(p:Parameters)(J:Ω→ℂ × ℂ)(w:V→GraphNonreal)(z:Ω × ProposalSample (N n) d):C.B × (V→EndpointMatrix):=
 ((D.microscopicCountingState n z.1 0 p.scale 0,J z.1),fun v=>D.microscopicCenteredMatrix n 0 p (w v) z)
omit [Fintype V] in
theorem mraw {d:ℕ}{N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω](D:RegularSpectralData d N Ω)(n:ℕ)(p:Parameters)(J:Ω→ℂ × ℂ)(hJ:Measurable J)(w:V→GraphNonreal):Measurable (raw D n p J w):=
 (((D.measurable_microscopicCountingState n 0 p.scale 0).prodMk hJ).comp measurable_fst).prodMk (measurable_pi_lambda _ (fun v=>D.measurable_microscopicCenteredMatrix n 0 p (w v)))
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
   ((π.prod (iidLaw (markLaw p.p) I)).map (fun z=>(B z.1,fun v=>constructedField π X hX hm p ((w v).val,false) z))):=by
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
 have he:ν=π.map (fun s=>(X s).scalar):=by rw [show ν=(π.map B).map Prod.fst by rfl,Measure.map_map measurable_fst hB];rfl
 have hm':Integrable (fun s:AnchoredCountingState=>‖s.val.2‖) ν:=by
   rw [he]
   have hfun:Measurable (fun s:AnchoredCountingState=>‖s.val.2‖):=(measurable_snd.comp measurable_subtype_coe).norm
   have hmap:Measurable (fun s=>(X s).scalar):=PresentedState.measurable_scalar.comp hX
   exact (integrable_map_measure hfun.aestronglyMeasurable hmap.aemeasurable).mpr hm
 obtain ⟨R₀,_,_,hR₀,hbd⟩:=exists_atom_free_radii ν hm'
 let R:=fun k=>R₀ (k+1)
 have hR(k:ℕ):(k:ℝ)+1≤R k:=by simpa [R] using (hR₀ (k+1)).le
 have hRt:Tendsto R atTop atTop:=tendsto_atTop_mono hR (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
 have hb(k):∀ᵐ x ∂ρ,x.1.val.1.measure {-R k}=0 ∧ x.1.val.1.measure {R k}=0:=by
   have hh:∀ᵐ s ∂ν,s.val.1.measure {-R k}=0 ∧ s.val.1.measure {R k}=0:=hbd.mono (fun s hs=>⟨(hs (k+1)).2,(hs (k+1)).1⟩)
   exact ae_of_ae_map (p:=fun s:AnchoredCountingState=>s.val.1.measure {-R k}=0 ∧ s.val.1.measure {R k}=0) measurable_fst.aemeasurable hh
 let F: C.B × (V→EndpointMatrix) ≃ₜ C.B × (FieldCoordinate V→ℂ):=(Homeomorph.refl C.B).prodCongr (matrixFamilyCoordinates V)
 let fN:=fun n=>raw D (r n) p (J (r n)) w
 let fR:=fun k n=>sample D (r n) p (R k) (J (r n)) w
 let gR:=fun k (z:S × (I→Fin 4→ℝ))=>(B z.1,field X p (R k) (fun v=>((w v).val,false)) z)
 let g:=fun (z:S × (I→Fin 4→ℝ))=>(B z.1,fun v=>constructedField π X hX hm p ((w v).val,false) z)
 have mN(n):Measurable (fN n):=mraw D _ p _ (hJ _) w
 have mR(k n):Measurable (fR k n):=msample D _ p _ _ (hJ _) w
 have mGR(k):Measurable (gR k):=(hB.comp measurable_fst).prodMk (measurable_pi_lambda _ (fun v=>measurable_globalWindowField X hX p (R k) _))
 have mG:Measurable g:=(hB.comp measurable_fst).prodMk (measurable_pi_lambda _ (fun v=>measurable_constructedField π X hX hm p _))
 have mf:Measurable F:=F.continuous_toFun.measurable
 have mfi:Measurable F.symm:=F.symm.continuous_toFun.measurable
 have hfin(k):WeakLawConverges (fun n=>(Pn n).map (F ∘ fR k n)) (Q.map (F ∘ gR k)):=by
   have hw:=weakLaw_map _ _ (Vu.DefectActualSignedWindowField.actual hd N hn hi J hJ K hK r hr (R k) leaf w π X hX Jlim hJlim hbase (hb k)) F F.continuous_toFun
   change WeakLawConverges (fun n=>((Pn n).map (fR k n)).map F) ((Q.map (gR k)).map F) at hw
   simpa only [Measure.map_map mf (mR k _),Measure.map_map mf (mGR k)] using hw
 have hw:=weakLaw_of_state_coordinate_truncations Pn Q (fun n=>F ∘ fN n) (fun k n=>F ∘ fR k n) (fun k=>F ∘ gR k) (F ∘ g)
   (fun n=>mf.comp (mN n)) (fun k n=>mf.comp (mR k n)) (fun k=>mf.comp (mGR k)) (mf.comp mG) (fun _ _ _=>rfl) (fun _ _=>rfl) hfin
   (fun k ε δ hε hδ=>by obtain ⟨v,i,j⟩:=k;simpa only [dist_eq_norm] using Vu.DefectActualSignedFieldTruncation.actual d hd N hn hi (w v) R hR r hr i j ε δ hε hδ)
   (fun k ε δ hε hδ=>by obtain ⟨v,i,j⟩:=k;simpa only [dist_eq_norm] using prob π X hX hm p R hRt ((w v).val,false) i j ε δ hε hδ)
 have hh:=weakLaw_map _ _ hw F.symm F.symm.continuous_toFun
 have h₁(n):((Pn n).map (F ∘ fN n)).map F.symm=(Pn n).map (fN n):=by rw [Measure.map_map mfi (mf.comp (mN n))];congr 1
 have h₂:(Q.map (F ∘ g)).map F.symm=Q.map g:=by rw [Measure.map_map mfi (mf.comp mG)];congr 1
 simpa only [h₁,h₂] using hh
#print axioms actual
end Vu.DefectActualSignedCenteredField
