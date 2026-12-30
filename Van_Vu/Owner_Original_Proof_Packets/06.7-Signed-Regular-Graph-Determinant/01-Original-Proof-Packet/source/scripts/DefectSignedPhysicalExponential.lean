import scripts.DefectSignedChargedExponential
import scripts.DefectSignedOrdinaryTaggedJet
import scripts.DefectSignedSourceMoments
import scripts.DefectSignedWickValuePair
/-! At time zero the reconstructing determinant factors cancel exactly.
The remaining exponential weight is a function of the correlated marked
base only. Gaussian contraction can therefore be taken conditionally. -/
noncomputable section
open MeasureTheory Filter BourgadeHuang GeneralizedBulk GeneralizedBulk.Gaussian GeneralizedBulk.Exterior
open Vu.DefectSignedTaggedExterior Vu.DefectSignedChargedPolynomial Vu.DefectSignedSourceMoments Vu.DefectChargedPhase
open scoped Topology Classical BigOperators
namespace Vu.DefectSignedPhysicalExponential
variable {S I:Type*}[MeasurableSpace S][Countable I][Infinite I]{n:ℕ}
variable (P:Measure S)[IsProbabilityMeasure P](X:S→PresentedState I)(mX:Measurable X)(hm:Integrable (fun x=>‖(X x).scalar.val.2‖) P)(p:Parameters)
local notation "Z" => constructedZ P X mX hm p
local notation "M" => constructedMatrix P X mX hm p
local notation "L" => constructedDerivative P X mX hm p
local notation "J" => gaussianExteriorJet P X mX hm p
local notation "Q" => P.prod (iidLaw (markLaw p.p) I)
def W (T:S→Tag)(v:Fin n→NonrealSpectral)(r:Fin n→ℂ)(x:S):ℂ:=(T x).1*(T x).2*expSum (X x).scalar (fun i=>(v i).val) r
def rawA (T:S→Tag)(w:NonrealSpectral)(v:Fin n→NonrealSpectral)(r:Fin n→ℂ)(z:S × (I→Fin 4→ℝ)):ℂ:=W X T v r z.1*Marked.h Z w.val z.1 z.2
def rawD (T:S→Tag)(a w:NonrealSpectral)(v:Fin n→NonrealSpectral)(r:Fin n→ℂ)(z:S × (I→Fin 4→ℝ)):ℂ:=
 let h:=fun b=>Marked.h Z b z.1 z.2
 W X T v r z.1*(Marked.dh p (fun x=>(X x).scalar) Z w.val z.1 z.2+h w.val*(h (star a.val)-h a.val+(∑i,r i*Marked.ds Z (v i).val z.1 z.2)))
theorem actual (T:S→Tag)(a w:NonrealSpectral)(v:Fin n→NonrealSpectral)(r:Fin n→ℂ)(hl:∀ᵐ x ∂P,anchoredLinearCoefficient (X x).scalar=0):
 let τ:=Vu.DefectSignedOrdinaryTaggedJet.tags P X mX hm p T a
 ∀ᵐ z ∂Q,Vu.DefectSignedChargedExponential.A a w v r (τ z,J z)=rawA P X mX hm p T w v r z ∧
 Vu.DefectSignedChargedExponential.D a w v r (τ z,J z)=rawD P X mX hm p T a w v r z:=by
 intro τ
 filter_upwards [constructedMatrix_ae_isUnit P X mX hm p hl,Vu.DefectSignedWickValuePair.starH P X mX hm p a.val a.property] with z hz hr
 have hm'(b):reconstructedMatrix (J z) b=M z b:=reconstructedMatrix_jetOfRaw _ _ _ _ (hz b)
 have hs(b):reconstructedScalar (J z) b=anchoredNevanlinna (X z.1).scalar b.val:=reconstructedScalar_jetOfRaw _ _ _ _ (hz b)
 have hL(b):reconstructedDerivative (J z) b=L z b:=reconstructedDerivative_jetOfRaw _ _ _ _ (hz b)
 have hn:unitPhase (M z a).det≠0:=by intro h;have he:=unitPhase_norm (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hz a)));rw [h,norm_zero] at he;norm_num at he
 have hg:gain a (τ z,J z)=(T z.1).1*(T z.1).2:=by
   unfold gain;dsimp only [τ,Vu.DefectSignedOrdinaryTaggedJet.tags];rw [hm']
   calc
     _=(T z.1).1*(T z.1).2*(unitPhase (M z a).det*(unitPhase (M z a).det)⁻¹):=by ring
     _=_:=by rw [mul_inv_cancel₀ hn,mul_one]
 have htrace(b):signObservable (J z) b=Marked.h Z b.val z.1 z.2:=by rw [signObservable,hm'];exact trace_constructedMatrix_eq_h P X mX hm p z b
 have hresp:signResponse (J z) w=Marked.dh p (fun x=>(X x).scalar) Z w.val z.1 z.2:=by rw [signResponse,hm'];rfl
 have hscalar(b):scalarResponse (J z) b=Marked.ds Z b.val z.1 z.2:=by rw [scalarResponse,hL];exact (ds_eq_trace_constructedDerivative P X mX hm p z b).symm
 simp only [Vu.DefectSignedChargedExponential.A,Vu.DefectSignedChargedExponential.D,Vu.DefectSignedChargedExponential.source,Vu.DefectSignedChargedExponential.response,rawA,rawD,W,expSum,drift,hg,htrace,hresp,hscalar,hs,hr]
 constructor <;> ring
#print axioms actual
end Vu.DefectSignedPhysicalExponential
