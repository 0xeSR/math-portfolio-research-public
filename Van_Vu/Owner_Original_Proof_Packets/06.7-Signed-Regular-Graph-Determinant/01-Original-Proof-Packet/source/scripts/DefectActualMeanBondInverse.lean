import scripts.DefectActualMeanBondPolynomial
/-! Derive b D = Q from the original graph's literal two-site edge
deletion. The center denominator has inverse norm ≤2 at all positive
imaginary heights and no exceptional old/alternate matching is needed. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualOldMarkedCavity Vu.DefectActualTreeCavityNormalization Vu.DefectKestenMcKayCavityGlue
  Vu.DefectActualConditionalSwitchDrift Vu.DefectActualEdgeResolventMoments Vu.DefectActualSimpleSwitchRatio
  Vu.DefectActualCappedEdgeMoment Vu.DefectActualRegularSwitchLaw Vu.DefectActualWeightedCross
  Vu.DefectActualPairedCompletion Vu.DefectActualMeanBondPolynomial Vu.DefectActualPairedEntryCap
namespace Vu.DefectActualMeanBondInverse
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def denom (G:Graph N d) (η:ℝ) (e:OrientedEdge G):ℂ:=(1-p G η e)^2-u G η e*v G η e
def treeD (m h:ℂ):ℂ:=(1+m*h)^2-m^2
theorem raw (G:Graph N d) (η:ℝ) (hη:0<η) (e:OrientedEdge G):
    denom G η e*cavity G e η=cavityNumerator G η e:=by
  let k:=old G (edgeSite e) η;let D:=cut G (edgeSite e) η
  let a:I 1:=(0,false);let b:I 1:=(0,true)
  have hc:=cut_equation G (edgeSite e) η hη
  have h1:=congrArg (fun H:Matrix (I 1) (I 1) ℂ=>H a b) hc
  have h2:=congrArg (fun H:Matrix (I 1) (I 1) ℂ=>H b b) hc
  change D a b=((k+k*Vu.DefectActualPairedEntryCap.J*D):Matrix (I 1) (I 1) ℂ) a b at h1
  change D b b=((k+k*Vu.DefectActualPairedEntryCap.J*D):Matrix (I 1) (I 1) ℂ) b b at h2
  simp only [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_one,
    Vu.DefectActualPairedEntryCap.J,Vu.DefectActualPairedEntryCap.swap,a,b,Prod.mk.injEq,Bool.not_true,Bool.not_false,true_and,
    Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,mul_zero,mul_one,zero_add,add_zero] at h1 h2
  have hU:k (0,false) (0,false)=u G η e:=by simp only [k,old,Vu.DefectActualPairedCompletion.comp_apply,edgeSite,Bool.false_eq_true,if_false];rfl
  have hV:k (0,true) (0,true)=v G η e:=by simp only [k,old,Vu.DefectActualPairedCompletion.comp_apply,edgeSite,if_true];rfl
  have hp:k (0,false) (0,true)=p G η e:=by simp only [k,old,Vu.DefectActualPairedCompletion.comp_apply,edgeSite,Bool.false_eq_true,if_false,if_true];rfl
  have hp':k (0,true) (0,false)=p G η e:=by
    simp only [k,old,Vu.DefectActualPairedCompletion.comp_apply,edgeSite,Bool.false_eq_true,if_false,if_true];exact shifted_inverse_symmetric G η _ _
  have hb:D (0,false) (0,true)=cavity G e η:=by simp only [D,cut,Vu.DefectActualPairedCompletion.comp_apply,edgeSite,Bool.false_eq_true,if_false,if_true,cavity]
  rw [hU,hp,hb] at h1
  rw [hV,hp',hb] at h2
  unfold denom cavityNumerator
  linear_combination (1-p G η e)*h1+(u G η e)*h2
theorem tree_eq (m h:ℂ) (hm:h*(1+m*h)=m):treeD m h=1+m*h:=by
  unfold treeD;linear_combination m*hm
theorem tree_cancel (m h:ℂ) (hm:h*(1+m*h)=m):treeD m h*(1-h^2)=1:=by
  rw [tree_eq m h hm];linear_combination -h*hm
theorem tree_inv_cap (m h:ℂ) (hm:h*(1+m*h)=m) (hh:‖h‖≤1):‖(treeD m h)⁻¹‖≤2:=by
  have t:=tree_cancel m h hm
  have hD:treeD m h≠0:=fun h=>by rw [h,zero_mul] at t;exact zero_ne_one t
  have inv:(treeD m h)⁻¹=1-h^2:=by
    apply mul_left_cancel₀ hD;rw [mul_inv_cancel₀ hD,t]
  rw [inv];refine (norm_sub_le _ _).trans ?_
  rw [norm_one,norm_pow]
  nlinarith [mul_self_le_mul_self (norm_nonneg h) hh]
theorem tree_edge (d:ℕ) (η:ℝ) (hη:0<η) (hd:3≤d):
    -(center d η)*(g d η)=(1+((η:ℂ)*Complex.I)*center d η)/(d:ℂ):=by
  let Q:=(-(η:ℂ)*Complex.I)-(d:ℂ)*g d η
  have hm':center d η≠0:=by intro he;exact g_ne_zero d η hd hη (by simpa only [he,zero_mul,add_zero,mul_one] using center_law d η hd hη)
  have hQ:Q≠0:=by intro he;exact hm' (show Q⁻¹=0 by rw [he,_root_.inv_zero])
  have hw:Q*center d η=1:=mul_inv_cancel₀ hQ
  apply (eq_div_iff (by exact_mod_cast (show d≠0 by omega) : (d:ℂ)≠0)).mpr
  dsimp only [Q] at hw;linear_combination hw
#print axioms raw
#print axioms tree_inv_cap
#print axioms tree_edge
end Vu.DefectActualMeanBondInverse
