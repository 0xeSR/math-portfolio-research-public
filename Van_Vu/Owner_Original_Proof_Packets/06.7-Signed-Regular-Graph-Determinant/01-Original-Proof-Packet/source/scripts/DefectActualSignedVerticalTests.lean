import scripts.DefectActualSignedVerticalBoundary
import GeneralizedBulk.Graph.FiniteVariance
/-! A uniform comparison of the *true signed* Fourier coefficient with a
single nonreal anchor. The bounded test can vary arbitrarily over the
whole graph. No simultaneous coupling over anchor heights is required. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology
open Vu.DefectUniformGraphEndpoint Vu.DefectActualSignedVerticalBoundary Vu.DefectChargedPhase Vu.DefectSignedCharacteristicSplit
namespace Vu.DefectActualSignedVerticalTests
theorem unit_le (z:ℂ):‖unitPhase z‖≤1:=by
 by_cases h:z=0
 · subst z;simp [unitPhase]
 · exact (unitPhase_norm h).le
theorem finite {N d:ℕ}[Nonempty (RegularGraph N d)](Y a:ℝ)(ha:0≤a)(W:RegularGraph N d→ℂ)(hW:∀g,‖W g‖≤1):
 ‖(∫g,(signMark (detReal g):ℂ)*W g ∂regularGraphLaw N d)-(∫g,smoothPhase g Y*W g ∂regularGraphLaw N d)‖≤
 a+2*(regularGraphLaw N d).real {g|a<‖smoothPhase g Y-(signMark (detReal g):ℂ)‖}:=by
 let μ:=regularGraphLaw N d
 let A:Set (RegularGraph N d):={g|a<‖smoothPhase g Y-(signMark (detReal g):ℂ)‖}
 let S:=fun g:RegularGraph N d=>(signMark (detReal g):ℂ)
 let P:=fun g:RegularGraph N d=>smoothPhase g Y
 have hI:Integrable (A.indicator (fun _=>(2:ℝ))) μ:=GeneralizedBulk.Graph.integrable_finiteUniform_real _
 have hsz(g):‖S g*W g-P g*W g‖≤a+A.indicator (fun _=>(2:ℝ)) g:=by
   rw [←sub_mul,norm_mul]
   apply (mul_le_mul_of_nonneg_left (hW g) (norm_nonneg _)).trans
   rw [mul_one,norm_sub_rev]
   by_cases h:g∈A
   · rw [indicator_of_mem h]
     have hP:‖P g‖≤1:=unit_le _
     have hS:‖S g‖≤1:=by change ‖(signMark (detReal g):ℂ)‖≤1;rw [←realphase];exact unit_le _
     linarith only [norm_sub_le (P g) (S g),hS,hP,ha]
   · rw [indicator_of_not_mem h,add_zero];exact le_of_not_gt h
 have hsi:Integrable (fun g=>S g*W g) μ:=GeneralizedBulk.Graph.integrable_finiteUniform_complex _
 have hpi:Integrable (fun g=>P g*W g) μ:=GeneralizedBulk.Graph.integrable_finiteUniform_complex _
 have hb:=norm_integral_le_of_norm_le (μ:=μ) (f:=fun g=>S g*W g-P g*W g) ((integrable_const a).add hI) (Eventually.of_forall hsz)
 change ‖∫g,S g*W g-P g*W g ∂μ‖≤∫g,a+A.indicator (fun _=>(2:ℝ)) g ∂μ at hb
 rw [integral_sub hsi hpi,integral_add (integrable_const a) hI,integral_const,integral_indicator_const _ A.toFinite.measurableSet] at hb
 simpa only [measureReal_univ_eq_one,smul_eq_mul,one_mul,mul_comm (μ.real A) 2] using hb
theorem actual(d:ℕ)(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (ε:ℝ)(hε:0<ε):∃Y₀:ℝ,0<Y₀ ∧ ∀Y:ℝ,0≤Y→Y≤Y₀→∀ᶠ n in atTop,∀W:RegularGraph (N n) d→ℂ,(∀g,‖W g‖≤1)→
 ‖(∫g,(signMark (detReal g):ℂ)*W g ∂regularGraphLaw (N n) d)-(∫g,smoothPhase g Y*W g ∂regularGraphLaw (N n) d)‖<ε:=by
 obtain ⟨Y₀,hY₀,H⟩:=Vu.DefectActualSignedVerticalBoundary.actual d hd N hn hi (ε/8) (ε/2) (by positivity) (half_pos hε)
 refine ⟨Y₀,hY₀,?_⟩;intro Y hY hlo
 filter_upwards [H Y hY hlo] with n hh
 intro W hW;apply (finite Y (ε/2) (half_pos hε).le W hW).trans_lt
 linarith only [hh,hε]
#print axioms actual
end Vu.DefectActualSignedVerticalTests
