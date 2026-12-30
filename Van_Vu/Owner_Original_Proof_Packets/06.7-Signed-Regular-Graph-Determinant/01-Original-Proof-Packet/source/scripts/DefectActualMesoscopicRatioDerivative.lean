import scripts.DefectActualMesoscopicRemovableTest
import scripts.DefectActualTracePositiveHeightContinuity
/-! Literal determinant-ratio derivative in height. When multiplied
by the inversion test, the forward and conjugate resolvent differences
in both Wirtinger directions have no inverse determinant anywhere. -/
noncomputable section
open Filter
open scoped Classical ComplexConjugate BigOperators
open Vu.DefectActualSpectralLog Vu.DefectActualSimpleSwitchRatio Vu.DefectActualRegularSwitchLaw
 Vu.DefectActualEdgeResolventMoments Vu.DefectActualMesoscopicRemovableTest
namespace Vu.DefectActualMesoscopicRatioDerivative
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def f (x η:ℝ):ℂ:=(x:ℂ)-(η:ℂ)*Complex.I
theorem factor (x η:ℝ):HasDerivAt (f x) (-Complex.I) η:=by
 have h:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 η:=by simpa using (Complex.ofRealCLM.hasDerivAt (x:=η))
 simpa only [f,one_mul] using (h.mul_const Complex.I).const_sub (x:ℂ)
theorem prod {T:Type*} [DecidableEq T](S:Finset T)(x:T→ℝ)(η:ℝ)(hη:0<η):
 HasDerivAt (fun z=>∏j∈S,f (x j) z) ((-Complex.I)*(∏j∈S,f (x j) η)*(∑j∈S,(f (x j) η)⁻¹)) η:=by
 induction S using Finset.induction_on with
 | empty=>simp only [Finset.prod_empty,Finset.sum_empty,mul_zero];exact hasDerivAt_const η 1
 | @insert a S ha ih=>
   simp only [Finset.prod_insert ha,Finset.sum_insert ha]
   convert (factor (x a) η).mul ih using 1
   have he:f (x a) η*(f (x a) η)⁻¹=1:=mul_inv_cancel₀ (shifted_eigenvalue_nonzero _ η hη)
   linear_combination -(Complex.I*(∏j∈S,f (x j) η))*he
theorem graph {N d:ℕ}(G:Graph N d)(η:ℝ)(hn:0<N)(hη:0<η):
 HasDerivAt (fun z=>(shifted G z).det) ((-Complex.I)*(shifted G η).det*(N:ℂ)*signal G η) η:=by
 let A:=G.val.adjMatrix ℂ;let hr:=shifted_adjacency_hermitian G
 have hid(z:ℝ):(shifted G z).det=∏j:Fin N,f (hr.eigenvalues j) z:=shifted_det_eq_prod A hr ((z:ℂ)*Complex.I)
 have hs:(N:ℂ)*signal G η=∑j:Fin N,(f (hr.eigenvalues j) η)⁻¹:=by
   have hz:(N:ℂ)≠0:=by exact_mod_cast hn.ne'
   calc
     _=(shifted G η)⁻¹.trace:=by unfold signal;field_simp [hz]
     _=_:=shifted_inverse_spectral_trace A hr η hη
 simp_rw [hid];rw [mul_assoc _ (N:ℂ) _,hs];exact prod Finset.univ hr.eigenvalues η hη
def diff {T:Type*}{N d:ℕ}(τ:T≃T)(G:T→Graph N d)(η:ℝ)(s:T):ℂ:=signal (G (τ s)) η-signal (G s) η
theorem switched {T:Type*}{N d:ℕ}(τ:T≃T)(G:T→Graph N d)(η:ℝ)(s:T)(hn:0<N)(hη:0<η):
 HasDerivAt (fun t=>graphRatio τ G t s) ((-Complex.I)*(N:ℂ)*graphRatio τ G η s*diff τ G η s) η:=by
 have h₁:=graph (G (τ s)) η hn hη;have h₂:=graph (G s) η hn hη;have hz:=shifted_det_nonzero (G s) η hη
 unfold graphRatio diff;convert h₁.div h₂ hz using 1;field_simp [hz];ring
theorem removed {T:Type*}{N d:ℕ}(τ:T≃T)(G:T→Graph N d)(η:ℝ)(s:T)(hn:0<N)(hη:0<η):
 let D:=graphRatio τ G η s;let δ:=diff τ G η s;let r:=deriv (fun t=>graphRatio τ G t s) η
 g D*δ=h₁ D*(Complex.I*r/(N:ℂ)) ∧ g D*star δ=h₂ D*star (Complex.I*r/(N:ℂ)):=by
 intro D δ r
 have h:r=(-Complex.I)*(N:ℂ)*D*δ:=(switched τ G η s hn hη).deriv
 have hz:(N:ℂ)≠0:=by exact_mod_cast hn.ne'
 have hh:Complex.I*r/(N:ℂ)=D*δ:=by rw [h];field_simp [hz];linear_combination -(N:ℂ)*D*δ*Complex.I_sq
 rw [hh,star_mul'];constructor
 · rw [←(products D).1];ring
 · rw [←(products D).2];ring
#print axioms graph
#print axioms switched
#print axioms removed
end Vu.DefectActualMesoscopicRatioDerivative
