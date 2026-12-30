import scripts.DefectSignedTaggedExterior
/-! The physical Gaussian ordinary rotation preserves both tags and the full
exterior jet simultaneously. Even the fused mark contains a literal random
matrix determinant phase, not an independent auxiliary tag. -/
noncomputable section
open MeasureTheory BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Gaussian GeneralizedBulk.Exterior
open Vu.DefectSignedTaggedExterior Vu.DefectChargedPhase
open scoped Classical
namespace Vu.DefectSignedOrdinaryTaggedJet
variable {S I:Type*}[MeasurableSpace S][Countable I]
variable (P:Measure S)[IsProbabilityMeasure P](X:S→PresentedState I)(hX:Measurable X)(hm:Integrable (fun s=>‖(X s).scalar.val.2‖) P)(p:Parameters)
def tags (T:S→Tag)(a:NonrealSpectral)(z:S × (I→Fin 4→ℝ)):Tag:=((T z.1).2,(T z.1).1*unitPhase (constructedMatrix P X hX hm p z a).det)
theorem mtags (T:S→Tag)(mT:Measurable T)(a:NonrealSpectral):Measurable (tags P X hX hm p T a):=by
 have h:Measurable (fun z:S × (I→Fin 4→ℝ)=>T z.1):=mT.comp measurable_fst
 exact h.snd.prodMk (h.fst.mul (Vu.DefectSignedExteriorTransform.mph.comp (continuous_id.matrix_det.measurable.comp (measurable_constructedMatrix P X hX hm p a))))
theorem actual (T:S→Tag)(mT:Measurable T)(a:NonrealSpectral)(t:ℝ):
 let Q:=P.prod (iidLaw (markLaw p.p) I)
 let J:=gaussianExteriorJet P X hX hm p
 let f:=fun z=>(tags P X hX hm p T a z,J z)
 (Q.map f).map (keep (action (ordinaryRotation t)))=Q.map f:=by
 intro Q J f
 let g:=jointMarkAction (I:=I) (S:=S) (realOrdinaryRotation t)
 have hg:=jointMarkAction_measurePreserving (I:=I) P p.p p.abs_p_lt_one (realOrdinaryRotation t) (realOrdinaryRotation_preserves_covariance t p.p)
 have mf:Measurable f:=(mtags P X hX hm p T mT a).prodMk (measurable_gaussianExteriorJet P X hX hm p)
 have he:(fun z=>f (g z))=ᵐ[Q](fun z=>keep (action (ordinaryRotation t)) (f z)):=by
   filter_upwards [constructed_raw_equivariant_ae P X hX hm p t] with z hz
   have ho:(ordinaryRotation t).transpose*ordinaryRotation t=1:=Matrix.mul_eq_one_comm.mp (ordinaryRotation_mul_transpose t)
   apply Prod.ext
   · change tags P X hX hm p T a (g z)=tags P X hX hm p T a z
     apply Prod.ext
     · rfl
     change (T z.1).1*unitPhase (constructedMatrix P X hX hm p (g z) a).det=_
     rw [show constructedMatrix P X hX hm p (g z) a=_ from hz.1 a,phase_orthogonal_conjugation _ _ ho];rfl
   · change jetOfRaw (constructedScalar X z) _ _=_
     rw [funext hz.1,funext hz.2]
     exact jetOfRaw_conjugate _ _ _ _ (ordinaryRotation_mul_transpose t) (ordinaryRotation_commutes_edge t)
 rw [Measure.map_map (mk (measurable_action _)) mf]
 change Q.map (fun z=>keep (action (ordinaryRotation t)) (f z))=Q.map f
 rw [←Measure.map_congr he]
 change Q.map (f ∘ g)=Q.map f
 rw [←Measure.map_map mf hg.measurable,hg.map_eq]
#print axioms actual
end Vu.DefectSignedOrdinaryTaggedJet
