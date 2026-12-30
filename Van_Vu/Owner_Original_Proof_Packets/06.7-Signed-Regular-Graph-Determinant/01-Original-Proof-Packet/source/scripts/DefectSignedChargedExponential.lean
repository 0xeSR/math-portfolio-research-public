import scripts.DefectSignedChargedPolynomial
/-! Exponentiate only finite weighted sums of true scalar resolvents.
This directly produces finite complex sources for compact-path approximation,
without inferring an infinite hierarchy from small-degree moments. -/
noncomputable section
open MeasureTheory ProbabilityTheory GeneralizedBulk GeneralizedBulk.Exterior GeneralizedBulk.Analysis
open Vu.DefectSignedTaggedExterior Vu.DefectSignedDetJacobi Vu.DefectChargedPhase Vu.DefectSignedChargedPolynomial
open scoped Topology Classical BigOperators
namespace Vu.DefectSignedChargedExponential
variable {I:Type*}{n:ℕ}
theorem stationary {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[SFinite P](T:Ω→Tag)(mT:Measurable T)(J:Ω→JetState I)(mJ:Measurable J)
 (f g:Pair I→ℂ)(mf:Measurable f)(mg:Measurable g)(hs:∀t:ℝ,P.map (fun z=>(T z,action (rotation t) (J z)))=P.map (fun z=>(T z,J z)))
 (hp:∀ᵐ z ∂P,∀t:ℝ,HasDerivAt (fun t:ℝ=>f (T z,action (rotation t) (J z))) (g (T z,action (rotation t) (J z))) t)
 (hF:Integrable (fun z=>f (T z,J z)) P)(hG:Integrable (fun z=>g (T z,J z)) P):
 (∫z,g (T z,J z) ∂P)=0:=by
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
 have h:=integral_response_eq_zero P (fun t z=>f (R t z)) (fun t z=>g (R t z))
   (by change Integrable (fun z=>f (R 0 z)) P;rw [h₀];exact hF) (by change Integrable (fun z=>g (R 0 z)) P;rw [h₀];exact hG) (mg.comp mR).aestronglyMeasurable
   (hp.mono (fun z hz t _=>hz t)) (law 1 _ mf) (fun t _=>law t _ mg)
 simpa only [h₀] using h
def source (v:Fin n→I)(r:Fin n→ℂ)(J:JetState I):ℂ:=∑i,r i*reconstructedScalar J (v i)
def response (v:Fin n→I)(r:Fin n→ℂ)(J:JetState I):ℂ:=∑i,r i*scalarResponse J (v i)
def A(a w:I)(v:Fin n→I)(r:Fin n→ℂ)(z:Pair I):ℂ:=gain a z*signObservable z.2 w*Complex.exp (source v r z.2)
def D(a w:I)(v:Fin n→I)(r:Fin n→ℂ)(z:Pair I):ℂ:=gain a z*(signResponse z.2 w+signObservable z.2 w*(drift a z+response v r z.2))*Complex.exp (source v r z.2)
theorem deriv(a w:I)(v:Fin n→I)(r:Fin n→ℂ)(z:Pair I)(hp:∀u,ImaginarySignDefinite (z.2.2 (u,false)))(t:ℝ):
 HasDerivAt (fun s:ℝ=>A a w v r (keep (action (rotation s)) z)) (D a w v r (keep (action (rotation t)) z)) t:=by
 let j:=fun s:ℝ=>action (rotation s) z.2
 have g':HasDerivAt (fun s:ℝ=>gain a (keep (action (rotation s)) z)) (drift a (keep (action (rotation t)) z)*gain a (keep (action (rotation t)) z)) t:=by
   simpa only [gain,keep,drift,signObservable,reconstructedMatrix_action] using inversePhasePath (z.2.2 (a,false)) (hp a) t (z.1.1*z.1.2)
 have h':HasDerivAt (fun s:ℝ=>signObservable (j s) w) (signResponse (j t) w) t:=by
   simpa only [j,signObservable,signResponse,reconstructedMatrix_action] using hasDerivAt_signTracePath (z.2.2 (w,false)) (hp w) t
 have s'(i):HasDerivAt (fun s:ℝ=>reconstructedScalar (j s) (v i)) (scalarResponse (j t) (v i)) t:=by
   simpa only [j,reconstructedScalar_action,scalarResponse,reconstructedDerivative_action,Matrix.mul_assoc] using hasDerivAt_scalarPath (z.2.1 (v i)) (z.2.2 (v i,false)) (z.2.2 (v i,true)) (hp (v i)) t
 have hs:HasDerivAt (fun s:ℝ=>source v r (j s)) (response v r (j t)) t:=HasDerivAt.sum (u:=Finset.univ) (fun i _=>(s' i).const_mul (r i))
 have he:=((Complex.hasDerivAt_exp (source v r (j t))).scomp t hs)
 have hh:=(g'.mul h').mul he
 convert hh using 1
 unfold D
 dsimp only [keep,Function.comp_apply,j,smul_eq_mul];ring
theorem mA(a w:I)(v:Fin n→I)(r:Fin n→ℂ):Measurable (A a w v r):=by
 have h:Measurable (source v r):=Finset.measurable_sum _ (fun i _=>(measurable_reconstructedScalar (v i)).const_mul _)
 exact (((mg a).mul ((measurable_signObservable w).comp measurable_snd)).mul (Complex.continuous_exp.measurable.comp (h.comp measurable_snd)))
theorem mD(a w:I)(v:Fin n→I)(r:Fin n→ℂ):Measurable (D a w v r):=by
 have h:Measurable (source v r):=Finset.measurable_sum _ (fun i _=>(measurable_reconstructedScalar (v i)).const_mul _)
 have h':Measurable (response v r):=Finset.measurable_sum _ (fun i _=>(measurable_scalarResponse (v i)).const_mul _)
 have m:Measurable (fun z:Pair I=>signObservable z.2 a):=(measurable_signObservable a).comp measurable_snd
 exact (((mg a).mul (((measurable_signResponse w).comp measurable_snd).add (((measurable_signObservable w).comp measurable_snd).mul (((continuous_star.measurable.comp m).sub m).add (h'.comp measurable_snd))))).mul (Complex.continuous_exp.measurable.comp (h.comp measurable_snd)))
#print axioms stationary
#print axioms deriv
end Vu.DefectSignedChargedExponential
