import GeneralizedBulk.Exterior.Flow
import Vu.DefectChargedFlow
import Vu.DefectChargedPhase
import Mathlib.Analysis.Calculus.Deriv.Mul
/-! Actual Jacobi differentiation for the finite four-port phase along the
HHW stationary rotation, not a formal derivative assumption. -/
noncomputable section
open Matrix GeneralizedBulk GeneralizedBulk.Exterior GeneralizedSwitching
open scoped BigOperators Classical
namespace Vu.DefectSignedDetJacobi
set_option maxHeartbeats 850000
variable {ι:Type*}[Fintype ι][DecidableEq ι]
omit [Fintype ι] in
private theorem moves_two (σ:Equiv.Perm ι)(hσ:σ≠1)(j:ι):∃k:ι,k≠j ∧ σ k≠k:=by
 by_contra! h
 apply hσ;ext i
 by_cases hi:i=j
 · subst i;by_contra hh
   have e:σ (σ j)=σ j:=h (σ j) hh
   exact hh (σ.injective e)
 · exact h i hi
theorem at_one (A:ℝ→Matrix ι ι ℂ)(V:Matrix ι ι ℂ)(t:ℝ)(hA:HasDerivAt A V t)(hone:A t=1):
 HasDerivAt (fun u=>(A u).det) (trace V) t:=by
 classical
 let sg:=fun σ:Equiv.Perm ι=>(Equiv.Perm.sign σ:ℤˣ).val
 let term:=fun (σ:Equiv.Perm ι)(u:ℝ)=>(sg σ:ℂ)*∏i,A u (σ i) i
 let slope:=fun σ:Equiv.Perm ι=>(sg σ:ℂ)*∑i:ι,(∏j ∈ (Finset.univ.erase i), A t (σ j) j) * V (σ i) i
 have hσ(σ:Equiv.Perm ι):HasDerivAt (term σ) (slope σ) t:=by
   have h:=HasDerivAt.finset_prod (u:=Finset.univ) (fun (i:ι) _=>hasDerivAt_pi.mp (hasDerivAt_pi.mp hA (σ i)) i)
   exact h.const_mul (sg σ:ℂ)
 have hs:=HasDerivAt.sum (u:=Finset.univ) (fun (σ:Equiv.Perm ι) _=>hσ σ)
 have hfunc(u:ℝ):(∑σ,term σ u)=(A u).det:=by simp only [term,sg,Matrix.det_apply']
 have hval:(∑σ,slope σ)=trace V:=by
   rw [Finset.sum_eq_single (1:Equiv.Perm ι)]
   · simp [slope,sg,hone,Matrix.trace,Matrix.one_apply,Equiv.Perm.one_apply]
   · intro σ _ hneq
     suffices (∑i:ι,(∏j∈(Finset.univ.erase i),A t (σ j) j)* V (σ i) i)=0 by simp [slope,this]
     apply Finset.sum_eq_zero;intro i _
     obtain ⟨j,hj,hj'⟩:=moves_two σ hneq i
     have h0:(∏k∈(Finset.univ.erase i),A t (σ k) k)=0:=Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩) (by rw [hone];simp [Matrix.one_apply,hj'])
     rw [h0,zero_mul]
   · simp
 simpa only [hfunc,hval] using hs
theorem jacobi (A:ℝ→Matrix ι ι ℂ)(V:Matrix ι ι ℂ)(t:ℝ)(hA:HasDerivAt A V t)(hu:IsUnit (A t)):
 HasDerivAt (fun s=>(A s).det) (trace ((A t)⁻¹*V)*(A t).det) t:=by
 let N:Matrix ι ι ℂ:=(A t)⁻¹
 have hNA:N*A t=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
 have hAN:A t*N=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
 have hp:HasDerivAt (fun s=>N*A s) (N*V) t:=by
   apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
   exact HasDerivAt.sum (u:=Finset.univ) (fun k _=>(hasDerivAt_pi.mp (hasDerivAt_pi.mp hA k) j).const_mul (N i k))
 have h:= (at_one (fun s=>N*A s) (N*V) t hp hNA).mul_const (A t).det
 have he(s:ℝ):(N*A s).det*(A t).det=(A s).det:=by
   have hdet:=congrArg Matrix.det hAN
   rw [Matrix.det_mul,Matrix.det_one] at hdet
   rw [Matrix.det_mul];calc N.det*(A s).det*(A t).det=(A t).det*N.det*(A s).det:=by ring
                            _ = _ :=by rw [hdet,one_mul]
 exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s=>(he s).symm))
open Vu.DefectChargedPhase
abbrev torque (M:Mat):ℂ:=trace (signMatrix*M)
theorem phasePath (K:Mat)(hK:ImaginarySignDefinite K)(t:ℝ):
 HasDerivAt (fun s=>unitPhase (resolventPath K s).det)
 ((torque (resolventPath K t)-star (torque (resolventPath K t)))*unitPhase (resolventPath K t).det) t:=by
 let M:=resolventPath K t
 have hK':=exteriorPath_resolvent_isUnit_of_signDefinite K hK t
 have hu:IsUnit M:=by
   change IsUnit (((edgeMatrix:Mat)-exteriorPath K t)⁻¹)
   rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_nonsing_inv,Ring.inverse_eq_inv];exact ((Matrix.isUnit_iff_isUnit_det _).mp hK').inv
 have hdet:=((Matrix.isUnit_iff_isUnit_det M).mp hu)
 have hh:=jacobi (resolventPath K) (matrixResponse M) t (hasDerivAt_resolventPath K hK t) hu
 have he:trace (M⁻¹*matrixResponse M)=2*torque M:=Vu.DefectChargedFlow.logarithmic_derivative_trace M M⁻¹ rotationGenerator signMatrix (Matrix.nonsing_inv_mul M hdet) (Matrix.mul_nonsing_inv M hdet)
 change HasDerivAt (fun s=>(resolventPath K s).det) (trace (M⁻¹*matrixResponse M)*M.det) t at hh
 rw [he] at hh
 have h:=unitPhase_hasDerivAt (fun s=>(resolventPath K s).det) t (2*torque M) hh (isUnit_iff_ne_zero.mp hdet)
 have halg(z:ℂ):Complex.I*((2*z).im:ℂ)=z-star z:=by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
 simpa only [halg] using h
theorem inversePhasePath (K:Mat)(hK:ImaginarySignDefinite K)(t:ℝ)(U:ℂ):
 HasDerivAt (fun s=>U*(unitPhase (resolventPath K s).det)⁻¹)
 ((star (torque (resolventPath K t))-torque (resolventPath K t))*(U*(unitPhase (resolventPath K t).det)⁻¹)) t:=by
 let M:=resolventPath K t
 have he:=exteriorPath_resolvent_isUnit_of_signDefinite K hK t
 have hD:M.det≠0:=by
   change (((edgeMatrix:Mat)-exteriorPath K t)⁻¹).det≠0
   rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv];exact inv_ne_zero (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp he))
 have hu:unitPhase M.det≠0:=by intro hz;have h:=unitPhase_norm hD;rw [hz,norm_zero] at h;norm_num at h
 have h:=((hasDerivAt_inv hu).scomp (h:=fun s:ℝ=>unitPhase (resolventPath K s).det) t (phasePath K hK t)).const_mul U
 convert h using 1 <;> dsimp only [M,Function.comp_apply,smul_eq_mul] at * <;> field_simp <;> ring
#print axioms jacobi
#print axioms phasePath
#print axioms inversePhasePath
end Vu.DefectSignedDetJacobi
