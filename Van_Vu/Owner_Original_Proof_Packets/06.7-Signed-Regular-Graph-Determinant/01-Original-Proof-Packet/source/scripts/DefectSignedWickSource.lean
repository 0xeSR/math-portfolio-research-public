import scripts.DefectSignedPhysicalExponential
import GeneralizedBulk.Exterior.ConstructedStationarity
/-! Complete the physical Gaussian integrations at a finite collection of
complex exponential sources: the charge contributes D(w,a*)-D(w,a), and
the source derivatives contribute twice the usual interaction. -/
noncomputable section
open MeasureTheory Filter BourgadeHuang BourgadeHuang.RationalBulk GeneralizedBulk GeneralizedBulk.Gaussian GeneralizedBulk.Exterior
open scoped Topology Classical BigOperators
namespace Vu.DefectSignedWickSource
variable {S I:Type*}[MeasurableSpace S][Countable I][Infinite I]{n:ℕ}
variable (P:Measure S)[IsProbabilityMeasure P](X:S→PresentedState I)(mX:Measurable X)(hm:Integrable (fun x=>‖(X x).scalar.val.2‖) P)(p:Parameters)
local notation "Z" => constructedZ P X mX hm p
local notation "Q" => iidLaw (markLaw p.p) I
local notation "κ" => (Parameters.contractionCoefficient p:ℂ)
def head (s:AnchoredCountingState)(a w:ℂ):ℂ:=loopHead 1 s w+anchoredDividedDifference s w (star a)-anchoredDividedDifference s w a
def integrand (s:AnchoredCountingState)(a w:ℂ)(v r:Fin n→ℂ):ℂ:=head s a w+∑j,r j*(2*anchoredInteraction s w (v j))
theorem fiber (a w:NonrealSpectral)(v:Fin n→NonrealSpectral)(r:Fin n→ℂ)(hl:∀ᵐ x ∂P,anchoredLinearCoefficient (X x).scalar=0):
 ∀ᵐ x ∂P, let f:=fun u γ=>Marked.h Z u x γ
 let d:=fun γ=>Marked.dh p (fun x:S=>(X x).scalar) Z w.val x γ
 let c:=fun γ=>f w.val γ*(f (star a.val) γ-f a.val γ+∑j,r j*Marked.ds Z (v j).val x γ)
 (∫γ,d γ+c γ ∂Q)=κ*integrand (X x).scalar a.val w.val (fun j=>(v j).val) r:=by
 have wa:=Vu.DefectSignedWickValuePair.value P X mX hm p w.val a.val w.property a.property hl
 have wb:=Vu.DefectSignedWickValuePair.value P X mX hm p w.val (star a.val) w.property (by simpa using a.property) hl
 let wick:=constructedZ_wickFiberData P X mX hm p hl
 filter_upwards [wa,wb,wick.entry_wick,wick.diagonal_kernel w.val w.property] with x ha hb hx hk
 let f:=fun u γ=>Marked.h Z u x γ
 let d:=fun γ=>Marked.dh p (fun x:S=>(X x).scalar) Z w.val x γ
 let s:= (X x).scalar
 let A:=fun γ=>f w.val γ*f a.val γ
 let B:=fun γ=>f w.val γ*f (star a.val) γ
 let E:=fun j γ=>r j*(f w.val γ*Marked.ds Z (v j).val x γ)
 have hiD:Integrable d Q:=hx.integrable_shifted_drift _ _ (w.val,false)
 have hD:(∫γ,d γ ∂Q)=κ*loopHead 1 s w.val:=by
   have h:=calibrated_wick_drift p hx (anchoredNevanlinna s w.val) (w.val,false)
   rw [hk] at h;simpa only [loopHead,Complex.ofReal_one,div_one,show (2:ℂ)-1=1 by norm_num,one_mul] using h
 have hi(j):Integrable (E j) Q:=by
   have h:Integrable (fun γ=>2*(Matrix.trace (signMatrix*Z x (w.val,false) γ)*Matrix.trace (signMatrix*Z x ((v j).val,true) γ))) Q:=(hx.integrable_sign_trace_product _ _).const_mul 2
   apply Integrable.const_mul _ (r j)
   convert h using 1;funext γ;unfold f Marked.h Marked.ds;ring
 have hE(j):(∫γ,E j γ ∂Q)=r j*(κ*(2*anchoredInteraction s w.val (v j).val)):=by
   change (∫γ,r j*(f w.val γ*Marked.ds Z (v j).val x γ) ∂Q)=_
   have he:(fun γ=>f w.val γ*Marked.ds Z (v j).val x γ)=(fun γ=>2*(Matrix.trace (signMatrix*Z x (w.val,false) γ)*Matrix.trace (signMatrix*Z x ((v j).val,true) γ))):=by funext γ;unfold f Marked.h Marked.ds;ring
   rw [integral_const_mul,he,integral_const_mul,hx.sign_trace_covariance,particleKernel_interaction s w.property (v j).property]
   simp only [Parameters.contractionCoefficient];push_cast;ring
 have hsum:Integrable (fun γ=>∑j,E j γ) Q:=integrable_finset_sum _ (fun j _=>hi j)
 have hh:(fun γ=>d γ+f w.val γ*(f (star a.val) γ-f a.val γ+∑j,r j*Marked.ds Z (v j).val x γ))=(fun γ=>d γ+((B γ-A γ)+∑j,E j γ)):=by
   funext γ;dsimp only [A,B,E];simp only [mul_add,Finset.mul_sum,mul_sub];congr 2;apply Finset.sum_congr rfl;intro j _;ring
 change (∫γ,d γ+f w.val γ*(f (star a.val) γ-f a.val γ+∑j,r j*Marked.ds Z (v j).val x γ) ∂Q)=_
 have ha':Integrable A Q:=ha.1
 have hb':Integrable B Q:=hb.1
 have hsub:Integrable (fun γ=>B γ-A γ) Q:=hb'.sub ha'
 have hcross:Integrable (fun γ=>(B γ-A γ)+(∑j,E j γ)) Q:=hsub.add hsum
 rw [hh,integral_add hiD hcross,integral_add hsub hsum,integral_sub hb' ha',integral_finset_sum _ (fun j _=>hi j),hD]
 change κ*loopHead 1 s w.val+(((∫γ,f w.val γ*f (star a.val) γ ∂Q)-(∫γ,f w.val γ*f a.val γ ∂Q))+∑j,∫γ,E j γ ∂Q)=_
 rw [hb.2,ha.2];simp only [hE,integrand,head]
 have hsum':(∑j,r j*(κ*(2*anchoredInteraction s w.val (v j).val)))=κ*(∑j,r j*(2*anchoredInteraction s w.val (v j).val)):=by
   rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
 rw [hsum'];dsimp only [s];ring
#print axioms fiber
end Vu.DefectSignedWickSource
