import scripts.DefectSignedDetJacobi
import scripts.DefectSignedTaggedExterior
import GeneralizedBulk.Exterior.ConstructedStationarity
/-! Actual infinitesimal stationarity with the determinant charge: the extra
term is (conjugate torque - torque) times the original polynomial, not an
assumption about sign independence. -/
noncomputable section
open MeasureTheory ProbabilityTheory GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Exterior GeneralizedBulk.Analysis
open Vu.DefectSignedTaggedExterior Vu.DefectSignedDetJacobi Vu.DefectChargedPhase
open scoped Topology Classical
namespace Vu.DefectSignedChargedPolynomial
variable {I:Type*}{n:ℕ}
abbrev Pair (I:Type*):=Tag × JetState I
def gain(a:I)(z:Pair I):ℂ:=(z.1.1*z.1.2)*(unitPhase (reconstructedMatrix z.2 a).det)⁻¹
def drift(a:I)(z:Pair I):ℂ:=star (signObservable z.2 a)-signObservable z.2 a
def F(a w:I)(aux:Fin n→I)(z:Pair I):ℂ:=gain a z*polynomialObservable w aux z.2
def G(a w:I)(aux:Fin n→I)(z:Pair I):ℂ:=gain a z*(polynomialResponse w aux z.2+drift a z*polynomialObservable w aux z.2)
theorem mg(a:I):Measurable (gain a):=by
 have m:Measurable (fun z:Pair I=>unitPhase (reconstructedMatrix z.2 a).det):=Vu.DefectSignedExteriorTransform.mph.comp (continuous_id.matrix_det.measurable.comp ((measurable_reconstructedMatrix a).comp measurable_snd))
 exact ((measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_fst)).mul m.inv
theorem mF(a w:I)(aux:Fin n→I):Measurable (F a w aux):=(mg a).mul ((measurable_polynomialObservable w aux).comp measurable_snd)
theorem mG(a w:I)(aux:Fin n→I):Measurable (G a w aux):=by
 have mh:Measurable (fun z:Pair I=>signObservable z.2 a):=(measurable_signObservable a).comp measurable_snd
 exact (mg a).mul (((measurable_polynomialResponse w aux).comp measurable_snd).add (((continuous_star.measurable.comp mh).sub mh).mul ((measurable_polynomialObservable w aux).comp measurable_snd)))
theorem deriv(a w:I)(aux:Fin n→I)(z:Pair I)(hp:∀v,ImaginarySignDefinite (z.2.2 (v,false)))(t:ℝ):
 HasDerivAt (fun t:ℝ=>F a w aux (keep (action (rotation t)) z)) (G a w aux (keep (action (rotation t)) z)) t:=by
 have h:=inversePhasePath (z.2.2 (a,false)) (hp a) t (z.1.1*z.1.2)
 have hg:HasDerivAt (fun t:ℝ=>gain a (keep (action (rotation t)) z)) (drift a (keep (action (rotation t)) z)*gain a (keep (action (rotation t)) z)) t:=by
   simpa only [gain,keep,drift,signObservable,reconstructedMatrix_action] using h
 have hh:=hg.mul (hasDerivAt_polynomialObservable z.2 w aux hp t)
 convert hh using 1
 change _=_;unfold G;dsimp only [keep];ring
theorem zero {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[SFinite P](T:Ω→Tag)(mT:Measurable T)(J:Ω→JetState I)(mJ:Measurable J)
 (a w:I)(aux:Fin n→I)(hs:∀t:ℝ,P.map (fun z=>(T z,action (rotation t) (J z)))=P.map (fun z=>(T z,J z)))
 (hp:∀ᵐ z ∂P,∀v,ImaginarySignDefinite ((J z).2 (v,false)))
 (hF:Integrable (fun z=>F a w aux (T z,J z)) P)(hG:Integrable (fun z=>G a w aux (T z,J z)) P):
 (∫z,G a w aux (T z,J z) ∂P)=0:=by
 let R:=fun (t:ℝ) (z:Ω)=>(T z,action (rotation t) (J z))
 have mR:Measurable (fun z:ℝ × Ω=>R z.1 z.2):=(mT.comp measurable_snd).prodMk ((measurable_jointAction (I:=I)).comp (measurable_fst.prodMk (mJ.comp measurable_snd)))
 have m₀:Measurable (fun z=>(T z,J z)):=mT.prodMk mJ
 have h₀:R 0=fun z=>(T z,J z):=by funext z;simp [R]
 have law (t:ℝ)(H:Pair I→ℂ)(mH:Measurable H):IdentDistrib (fun z=>H (R t z)) (fun z=>H (R 0 z)) P P:=by
   rw [h₀];have mt:Measurable (R t):=mT.prodMk ((measurable_action _).comp mJ)
   constructor
   · exact (mH.comp mt).aemeasurable
   · exact (mH.comp m₀).aemeasurable
   · change P.map (H ∘ R t)=P.map (H ∘ fun z=>(T z,J z))
     rw [←Measure.map_map mH mt,←Measure.map_map mH m₀];exact congrArg (Measure.map H) (hs t)
 have h:=integral_response_eq_zero P (fun t z=>F a w aux (R t z)) (fun t z=>G a w aux (R t z))
   (by change Integrable (fun z=>F a w aux (R 0 z)) P;rw [h₀];exact hF) (by change Integrable (fun z=>G a w aux (R 0 z)) P;rw [h₀];exact hG) ((mG a w aux).comp mR).aestronglyMeasurable
   (hp.mono (fun z hz t _=>deriv a w aux (T z,J z) hz t)) (law 1 _ (mF a w aux)) (fun t _=>law t _ (mG a w aux))
 simpa only [h₀] using h
#print axioms deriv
#print axioms zero
end Vu.DefectSignedChargedPolynomial
