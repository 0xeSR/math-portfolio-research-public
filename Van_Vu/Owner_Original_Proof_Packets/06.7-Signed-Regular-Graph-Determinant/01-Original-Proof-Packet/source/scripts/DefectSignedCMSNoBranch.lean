import BourgadeHuang.RationalBulk.ChargedCoefficientFormula
/-! The one-numerator/two-half-denominator charge sector kills every branch:
a physical sign pattern with one upper denominator cannot have an integral
number of upper numerator signs equal to 1/2. No point-process parity formula,
translation action, mixing, or ergodicity is assumed. The PDE and physical
growth estimates are explicit hypotheses of this independent analytic lemma. -/
noncomputable section
open BourgadeHuang BourgadeHuang.RationalBulk Filter Set
open scoped Topology BigOperators Classical
namespace Vu.DefectSignedCMSNoBranch
abbrev eta:Fin 2→Bool:=fun j=>decide (j.val=0)
theorem eta_count:CMS.signCount eta true=1:=by decide
theorem no_balance (e:Fin 1→Bool):(1:ℝ)*(CMS.signCount eta true:ℝ)≠2*(CMS.signCount e true:ℝ):=by
 rw [eta_count];push_cast;norm_num
 exact_mod_cast (show (1:ℕ)≠2*CMS.signCount e true by omega)
theorem base_cancellation (D:ℂ→ℂ)(b1 b2:ℂ):
 (2:ℂ)*((-1:ℂ)*D b1 + (1/2:ℂ)*D b1 + (1/2:ℂ)*D b2)= -D b1 +D b2:=by ring
theorem no_branch (F:CMS.Point (1+2)→ℂ)
 (ha:AnalyticOnNhd ℂ F (denominatorDomain 1 eta))
 (hP:∀z∈sectorialChamber (show (0:ℝ)<1 by norm_num) 1 eta,∀i,
   CMS.deformedOperator 1 (charges 1 1 2) i F z=0)
 (grow:∃C:ℝ,∀ᶠr:ℝ in atTop,‖F (fun i=>(r:ℂ)*coefficientDirection 1 1 eta i)‖≤C*Real.exp (r*CMS.binaryObservableRate 1 2))
 (bounded:∀ e:Fin 1→Bool,∃C:ℝ,∀ᶠr:ℝ in atTop,
   ‖F (CMS.twoScaleRay (fun i=>(i.val:ℝ)) (fun _=>0) (Fin.append e eta) 0 r)‖≤C):
 EqOn F (fun _=>0) (denominatorDomain 1 eta):=by
 have hβ:(0:ℝ)<1:=by norm_num
 have hn:((1:ℕ):ℝ)=((2:ℕ):ℝ)*1/2:=by norm_num
 have hA:=ha.mono (largeChamber_subset_denominatorDomain (sectorialRadius hβ 1 2) eta)
 obtain ⟨a,hexp,hu⟩:=existsUnique_sectorial_expansion hβ F eta hA (by simpa using hP)
 obtain ⟨C,hC⟩:=grow
 have hs:=physical_expansion_denominator_support hβ eta a (fun r=>F (fun i=>(r:ℂ)*coefficientDirection 1 1 eta i)) C
   (by filter_upwards [coefficientDirection_eventually_chamber (n:=1) hβ eta] with r hr; exact hexp hr) hC
 have hs':∀sigma,a sigma≠0→∀j,sigma (Fin.natAdd 1 j)=eta j:=by
   intro sigma h j;by_contra hj;exact h (hs sigma ⟨j,hj⟩)
 have hzero:a=(fun _=>0):=by
   apply coefficients_eq_of_numerator_comparison eta a (fun _=>0) hs (fun _ _=>rfl)
   intro e
   exact coefficient_unbalanced_eq_zero hβ hn eta F a hexp hs' e (no_balance e) (bounded e)
 apply eqOn_denominatorDomain_of_largeChamber F (fun _=>0) (sectorialRadius hβ 1 2) eta ha analyticOnNhd_const
 intro z hz
 simpa only [hzero,zero_mul,Finset.sum_const_zero] using hexp hz
#print axioms no_branch
#print axioms base_cancellation
end Vu.DefectSignedCMSNoBranch
