import scripts.DefectSignedWickSource
import scripts.DefectSignedWeightedIntegrability
/-! The actual stationary exponential response implies the scalar finite
source law after contracting the fresh Gaussian marks; the Fourier magnitude
and determinant phase stay jointly in the original base distribution. -/
noncomputable section
open MeasureTheory Filter BourgadeHuang GeneralizedBulk GeneralizedBulk.Analysis GeneralizedBulk.Gaussian GeneralizedBulk.Exterior
open Vu.DefectSignedTaggedExterior Vu.DefectSignedPhysicalExponential Vu.DefectSignedWickSource
open scoped Topology Classical BigOperators
namespace Vu.DefectSignedFiniteWardIntegral
variable {S I:Type*}[MeasurableSpace S][Countable I][Infinite I]{n:ℕ}
variable (P:Measure S)[IsProbabilityMeasure P](X:S→PresentedState I)(mX:Measurable X)(hm:Integrable (fun x=>‖(X x).scalar.val.2‖) P)(p:Parameters)
local notation "Z" => constructedZ P X mX hm p
local notation "Q" => iidLaw (markLaw p.p) I
local notation "J" => gaussianExteriorJet P X mX hm p
theorem rawD_integrable (all:∀k:ℕ,Integrable (fun x=>‖(X x).scalar.val.2‖^k) P)
 (T:S→Tag)(a w:NonrealSpectral)(v:Fin n→NonrealSpectral)(r:Fin n→ℂ)(hW:AllMoments P (W X T v r)):
 Integrable (rawD P X mX hm p T a w v r) (P.prod Q):=by
 let W₀:=W X T v r
 have hD:=Vu.DefectSignedWeightedIntegrability.drift P X mX hm p all W₀ hW w.property
 let t:=Vu.DefectSignedWeightedIntegrability.torque P X mX hm p
 let f:=fun (b:ℂ × Bool) z=>W₀ z.1*(t (w.val,false) z*t b z)
 have h(b):Integrable (f b) (P.prod Q):=Vu.DefectSignedWeightedIntegrability.pair P X mX hm p all W₀ hW (w.val,false) b
 let e:=fun i=>fun z=>(2*r i)*f ((v i).val,true) z
 have he(i):Integrable (e i) (P.prod Q):=(h ((v i).val,true)).const_mul _
 let d:=fun z:S × (I→Fin 4→ℝ)=>W₀ z.1*Marked.dh p (fun x=>(X x).scalar) Z w.val z.1 z.2
 have heq:rawD P X mX hm p T a w v r=fun z=>d z+(f (star a.val,false) z-f (a.val,false) z)+∑i,e i z:=by
   funext z;unfold rawD
   dsimp only [f,t,e,d,W₀,Vu.DefectSignedWeightedIntegrability.torque,Marked.h,Marked.ds]
   simp only [mul_add,mul_sub,Finset.mul_sum];ring_nf
 rw [heq];exact (hD.add ((h (star a.val,false)).sub (h (a.val,false)))).add (integrable_finset_sum _ (fun i _=>he i))
theorem finite (all:∀k:ℕ,Integrable (fun x=>‖(X x).scalar.val.2‖^k) P)(law:P.map (fun s=>(X s).scalar)=Vu.DefectSignedCMSMarkedSeries.law)
 (T:S→Tag)(mT:Measurable T)(hT:∀ᵐ x ∂P,‖(T x).1*(T x).2‖≤1)(a w:NonrealSpectral)(v:Fin n→NonrealSpectral)(r:Fin n→ℂ)
 (hl:∀ᵐ x ∂P,anchoredLinearCoefficient (X x).scalar=0)
 (hs:∀t:ℝ,(P.prod Q).map (fun z=>(Vu.DefectSignedOrdinaryTaggedJet.tags P X mX hm p T a z,action (rotation t) (J z)))=(P.prod Q).map (fun z=>(Vu.DefectSignedOrdinaryTaggedJet.tags P X mX hm p T a z,J z))):
 let f:=fun s=>W X T v r s*integrand (X s).scalar a.val w.val (fun i=>(v i).val) r
 Integrable f P ∧ (∫s,f s ∂P)=0:=by
 intro f
 let τ:=Vu.DefectSignedOrdinaryTaggedJet.tags P X mX hm p T a
 let A:=Vu.DefectSignedChargedExponential.A a w v r
 let D:=Vu.DefectSignedChargedExponential.D a w v r
 have hW:=Vu.DefectSignedSourceMoments.moments P (fun x=>(X x).scalar) (PresentedState.measurable_scalar.comp mX) law (fun x=>(T x).1*(T x).2) (mT.fst.mul mT.snd) hT (fun i=>(v i).val) r (fun i=>(v i).property)
 have hiA:Integrable (rawA P X mX hm p T w v r) (P.prod Q):=Vu.DefectSignedWeightedIntegrability.linear P X mX hm p all (W X T v r) hW (w.val,false)
 have hiD:=rawD_integrable P X mX hm p all T a w v r hW
 have ha:=Vu.DefectSignedPhysicalExponential.actual P X mX hm p T a w v r hl
 have hp:=constructedMatrix_ae_signDefinite P X mX hm p hl
 have hzero:=Vu.DefectSignedChargedExponential.stationary (P.prod Q) τ (Vu.DefectSignedOrdinaryTaggedJet.mtags P X mX hm p T mT a) J (measurable_gaussianExteriorJet P X mX hm p) A D (Vu.DefectSignedChargedExponential.mA _ _ _ _) (Vu.DefectSignedChargedExponential.mD _ _ _ _) hs
   (hp.mono (fun z hz t=>Vu.DefectSignedChargedExponential.deriv a w v r (τ z,J z) (fun b=>rawExterior_imaginary_signDefinite _ (hz b)) t))
   (hiA.congr (ha.mono (fun z hz=>hz.1.symm))) (hiD.congr (ha.mono (fun z hz=>hz.2.symm)))
 rw [integral_congr_ae (ha.mono (fun z h=>h.2)),integral_prod _ hiD] at hzero
 let k:ℂ:=p.contractionCoefficient
 have hk:k≠0:=Complex.ofReal_ne_zero.mpr p.contractionCoefficient_pos.ne'
 have hf:(fun x=>∫γ,rawD P X mX hm p T a w v r (x,γ) ∂Q)=ᵐ[P](fun x=>k*f x):=by
   filter_upwards [fiber P X mX hm p a w v r hl] with x hx
   change (∫γ,W X T v r x*_ ∂Q)=_
   rw [integral_const_mul,hx];dsimp only [f];ring
 rw [integral_congr_ae hf,integral_const_mul] at hzero
 have hi:Integrable (fun x=>k*f x) P:=hiD.integral_prod_left.congr hf
 constructor
 · convert hi.const_mul k⁻¹ using 1;funext x;rw [←mul_assoc,inv_mul_cancel₀ hk,one_mul]
 · exact (mul_eq_zero.mp hzero).resolve_left hk
#print axioms rawD_integrable
#print axioms finite
end Vu.DefectSignedFiniteWardIntegral
