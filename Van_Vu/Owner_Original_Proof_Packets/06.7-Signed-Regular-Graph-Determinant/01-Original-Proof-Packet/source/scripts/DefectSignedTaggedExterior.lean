import scripts.DefectActualSignedExteriorFiniteLaw
import GeneralizedBulk.ConstructedCriterion
import GeneralizedBulk.Exterior.FiniteValueLaw
/-! Lift every finite tagged exterior-law identity to the full analytic jet.
Both tags remain in the sigma algebra (no independent-tag supposition). -/
noncomputable section
open MeasureTheory Filter GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Exterior GeneralizedBulk.Analysis
open scoped Topology Classical
namespace Vu.DefectSignedTaggedExterior
abbrev Tag:=ℂ × ℂ
def keep {A B:Type*}(f:A→B)(z:Tag × A):Tag × B:=(z.1,f z.2)
theorem mk {A B:Type*}[MeasurableSpace A][MeasurableSpace B]{f:A→B}(hf:Measurable f):Measurable (keep f):=measurable_fst.prodMk (hf.comp measurable_snd)
def enc(z:Tag × ValueState):Tag × (NonrealSpectral→RawValue):=(z.1,fun i=>(z.2.1 i,z.2.2 i))
def dec(z:Tag × (NonrealSpectral→RawValue)):Tag × ValueState:=(z.1,((fun i=>(z.2 i).1),(fun i=>(z.2 i).2)))
theorem men:Measurable enc:=measurable_fst.prodMk ((measurable_finiteValueEvaluation id).comp measurable_snd)
theorem mde:Measurable dec:=measurable_fst.prodMk ((measurable_pi_lambda _ (fun i=>measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))).prodMk (measurable_pi_lambda _ (fun i=>measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))))
theorem unique (μ ν:Measure (Tag × ValueState))[IsFiniteMeasure μ]
 (hs:∀S:Finset NonrealSpectral,μ.map (keep (finiteValueEvaluation (fun i:S=>i.val)))=ν.map (keep (finiteValueEvaluation (fun i:S=>i.val)))):μ=ν:=by
 have he:μ.map enc=ν.map enc:=by
   apply measure_prod_pi_eq_of_finite_marginals;intro S
   let f:=fun z:Tag × (NonrealSpectral→RawValue)=>(z.1,S.restrict z.2)
   have mf:Measurable f:=measurable_fst.prodMk (measurable_pi_lambda _ (fun i=>(measurable_pi_apply i.val).comp measurable_snd))
   change (μ.map enc).map f=(ν.map enc).map f
   rw [Measure.map_map mf men,Measure.map_map mf men];exact hs S
 have h:=congrArg (Measure.map dec) he
 rw [Measure.map_map mde men,Measure.map_map mde men,show dec ∘ enc=id by rfl,Measure.map_id,Measure.map_id] at h
 exact h
theorem lift {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)(T:Ω→Tag)(mT:Measurable T)(J:Ω→JetState NonrealSpectral)(mJ:Measurable J)(Q:Mat)
 (hd:∀ᵐ z ∂P,∀w,Tendsto (horizontalDifference (fun u=>(J z).2 (u,false)) w) atTop (𝓝 ((J z).2 (w,true))))
 (hs:P.map (fun z=>(T z,action Q (valueOfJet (J z))))=P.map (fun z=>(T z,valueOfJet (J z)))):
 P.map (fun z=>(T z,action Q (J z)))=P.map (fun z=>(T z,J z)):=by
 have h:=congrArg (Measure.map (keep liftValueState)) hs
 have hs':Measurable (fun z=>(T z,action Q (valueOfJet (J z)))):=mT.prodMk ((measurable_action Q).comp (measurable_valueOfJet.comp mJ))
 have ht:Measurable (fun z=>(T z,valueOfJet (J z))):=mT.prodMk (measurable_valueOfJet.comp mJ)
 rw [Measure.map_map (mk measurable_liftValueState) hs',Measure.map_map (mk measurable_liftValueState) ht] at h
 refine (Measure.map_congr ?_).trans (h.trans (Measure.map_congr ?_))
 · filter_upwards [hd] with z hz;exact Prod.ext rfl (liftValueState_action_eq (J z) hz Q).symm
 · filter_upwards [hd] with z hz;exact Prod.ext rfl (liftValueState_eq_jet (J z) hz)
#print axioms unique
#print axioms lift
end Vu.DefectSignedTaggedExterior
