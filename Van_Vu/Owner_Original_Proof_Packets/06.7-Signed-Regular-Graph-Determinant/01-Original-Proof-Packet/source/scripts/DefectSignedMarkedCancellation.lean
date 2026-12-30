import scripts.DefectSignedWardPaths
import scripts.DefectSignedFiniteWardIntegral
import scripts.DefectActualSignedPhysicalTags
/-! The full charged Fourier mark has zero expectation on the correlated Sine
extension, by finite graph rotation, exact Gaussian contractions and CMS
annihilation. No independence of scalar and Fourier mark is used. -/
noncomputable section
open MeasureTheory Filter BourgadeHuang BourgadeHuang.RationalBulk GeneralizedBulk GeneralizedBulk.Analysis GeneralizedBulk.Gaussian GeneralizedBulk.Exterior
open Vu.DefectSignedTaggedExterior Vu.DefectSignedCompactSource Vu.DefectSignedWickSource Vu.DefectActualSignedPhysicalTags
open scoped Topology Classical BigOperators
namespace Vu.DefectSignedMarkedCancellation
variable {S I:Type*}[MeasurableSpace S][Countable I][Infinite I]
theorem zero (P:Measure S)[IsProbabilityMeasure P](X:S→PresentedState I)(mX:Measurable X)(hm:Integrable (fun x=>‖(X x).scalar.val.2‖) P)(p:Parameters)
 (all:∀k:ℕ,Integrable (fun x=>‖(X x).scalar.val.2‖^k) P)(law:P.map (fun s=>(X s).scalar)=Vu.DefectSignedCMSMarkedSeries.law)
 (T:S→Tag)(mT:Measurable T)(hT:∀ᵐ x ∂P,‖(T x).1*(T x).2‖≤1)(Y:ℝ)(hY:0<Y)
 (hl:∀ᵐ x ∂P,anchoredLinearCoefficient (X x).scalar=0):
 let Q:=P.prod (iidLaw (markLaw p.p) I)
 let J:=gaussianExteriorJet P X mX hm p
 let τ:=Vu.DefectSignedOrdinaryTaggedJet.tags P X mX hm p T (vertical Y hY)
 (∀t:ℝ,Q.map (fun z=>(τ z,action (rotation t) (J z)))=Q.map (fun z=>(τ z,J z)))→
 (∫s,(T s).1*(T s).2 ∂P)=0:=by
 intro Q J τ hs
 let B:=fun s=>(T s).1*(T s).2
 let C:=fun s=>if ‖B s‖≤1 then B s else 0
 have mB:Measurable B:=mT.fst.mul mT.snd
 have mC:Measurable C:=mB.ite (measurableSet_le mB.norm measurable_const) measurable_const
 have hc(s):‖C s‖≤1:=by dsimp [C];split_ifs with h;exact h;norm_num
 have heq:B=ᵐ[P]C:=hT.mono (fun s h=>by change B s=(if ‖B s‖≤1 then B s else 0);rw [if_pos h])
 have hf(w:ℂ)(hw:w.im≠0):FiniteWard P (fun s=>(X s).scalar) C (fun s=>head s ((Y:ℂ)*Complex.I) w) 1 w:=by
   intro V _ v r hv
   let e:Fin (Fintype.card V)≃V:=(Fintype.equivFin V).symm
   let vn:=fun j:Fin (Fintype.card V)=>(⟨v (e j),hv (e j)⟩:NonrealSpectral)
   have h:=Vu.DefectSignedFiniteWardIntegral.finite P X mX hm p all law T mT hT (vertical Y hY) ⟨w,hw⟩ vn (r ∘ e) hl hs
   let f:=fun x=>Vu.DefectSignedPhysicalExponential.W X T vn (r ∘ e) x*integrand (X x).scalar (vertical Y hY).val w (fun j=>(vn j).val) (r ∘ e)
   let g:=fun x=>C x*((head (X x).scalar ((Y:ℂ)*Complex.I) w+∑j,r j*((2/((1:ℝ):ℂ))*anchoredInteraction (X x).scalar w (v j)))*Complex.exp (∑j,r j*anchoredNevanlinna (X x).scalar (v j)))
   have H:f=ᵐ[P]g:=by
     filter_upwards [heq] with x hx
     have h₁: (∑j,r (e j)*anchoredNevanlinna (X x).scalar (v (e j)))=∑j,r j*anchoredNevanlinna (X x).scalar (v j):=Equiv.sum_comp e (fun j=>r j*anchoredNevanlinna (X x).scalar (v j))
     have h₂: (∑j,r (e j)*(2*anchoredInteraction (X x).scalar w (v (e j))))=∑j,r j*(2*anchoredInteraction (X x).scalar w (v j)):=Equiv.sum_comp e (fun j=>r j*(2*anchoredInteraction (X x).scalar w (v j)))
     dsimp only [f,g,Vu.DefectSignedPhysicalExponential.W,Vu.DefectSignedSourceMoments.expSum,integrand,Function.comp_apply,vn,vertical]
     rw [←hx,h₁,h₂];simp only [Complex.ofReal_one,div_one];dsimp only [B];ring
   exact ⟨h.1.congr H,(integral_congr_ae H.symm).trans h.2⟩
 have hw:=Vu.DefectSignedWardPaths.ward P (fun s=>(X s).scalar) (PresentedState.measurable_scalar.comp mX) law C mC hc Y hY hf
 have h:=Vu.DefectSignedCMSMarkedAnnihilator.cancel P (fun s=>(X s).scalar) (PresentedState.measurable_scalar.comp mX) law C mC hc Y hY hw
 exact (integral_congr_ae heq).trans h
#print axioms zero
end Vu.DefectSignedMarkedCancellation
