import scripts.DefectSignedWickReflection
import GeneralizedBulk.MarkedResponse
/-! The literal covariance of two *value* slots supplies the missing
divided-difference compensator, including the conjugated anchor slot. -/
noncomputable section
open MeasureTheory Filter BourgadeHuang GeneralizedBulk GeneralizedBulk.Gaussian GeneralizedBulk.Exterior
open scoped Topology Classical BigOperators
namespace Vu.DefectSignedWickValuePair
theorem diag(M:EndpointMatrix):Matrix.trace (signMatrix*M)=-M 0 0+M 1 1+M 2 2-M 3 3:=by
 rw [trace_sign_eq_sum]
 norm_num [endpointSign,Fin.sum_univ_succ,show (Fin.succ (2:Fin 3):Fin 4)=3 from rfl] <;> ring
variable {S I:Type*}[MeasurableSpace S][Countable I]
variable (P:Measure S)[IsProbabilityMeasure P](X:S→PresentedState I)(hX:Measurable X)(hm:Integrable (fun s=>‖(X s).scalar.val.2‖) P)(p:Parameters)
theorem starH(w:ℂ)(hw:w.im≠0):
 ∀ᵐ z ∂P.prod (iidLaw (markLaw p.p) I),star (Marked.h (constructedZ P X hX hm p) w z.1 z.2)=Marked.h (constructedZ P X hX hm p) (star w) z.1 z.2:=by
 have ht:∀ᵐ z ∂P.prod (iidLaw (markLaw p.p) I),∀i:Fin 4,star (constructedField P X hX hm p (w,false) z i i)=constructedField P X hX hm p (star w,false) z i i:=ae_all_iff.mpr (fun i=>Vu.DefectSignedWickReflection.entry P X hX hm p w hw i i)
 filter_upwards [ht] with z hz
 simp only [Marked.h,diag,constructedZ,star_sub,star_add,star_neg,hz]
theorem value(w v:ℂ)(hw:w.im≠0)(hv:v.im≠0)(hl:∀ᵐ x ∂P,anchoredLinearCoefficient (X x).scalar=0):
 ∀ᵐ x ∂P, let h:=Marked.h (constructedZ P X hX hm p)
 Integrable (fun γ=>h w x γ*h v x γ) (iidLaw (markLaw p.p) I) ∧
 (∫γ,h w x γ*h v x γ ∂iidLaw (markLaw p.p) I)=(p.contractionCoefficient:ℂ)*anchoredDividedDifference (X x).scalar w v:=by
 filter_upwards [constructedZ_entryWick P X hX hm p,hl] with x hx hc
 exact ⟨hx.integrable_sign_trace_product _ _,by
    have ht:=hx.sign_trace_covariance (w,false) (v,false)
    rw [Vu.DefectSignedWickReflection.kernel _ hc hw hv] at ht
    simpa only [Marked.h,Parameters.contractionCoefficient,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_ofNat] using ht⟩
#print axioms starH
#print axioms value
end Vu.DefectSignedWickValuePair
