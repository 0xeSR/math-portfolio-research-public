import scripts.DefectActualCappedBondMean
import scripts.DefectActualHYMarkedDeletion
/-! Concrete local residual budget for the graphwise capped mean.
All exceptional old-data terms are charged linearly in edge mass; no
inverse of a discarded matrix block occurs. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualConditionalSwitchDrift Vu.DefectActualEdgeResolventMoments Vu.DefectActualMeanBondInverse
  Vu.DefectActualCappedEdgeMoment Vu.DefectActualRegularSwitchLaw Vu.DefectActualWeightedCross
  Vu.DefectActualMeanBondPolynomial Vu.DefectActualCappedBondMean
namespace Vu.DefectActualBondRemainder
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem den_bound (U V p m p₀:ℂ) (δ:ℝ) (_hδ:0≤δ) (hδ₁:δ≤1) (hm:‖m‖≤1) (hc:‖p₀‖≤1)
    (hU:‖U-m‖≤δ) (hV:‖V-m‖≤δ) (hp:‖p-p₀‖≤δ):
    ‖((1-p₀)^2-m^2)-((1-p)^2-U*V)‖≤8*δ:=by
  have hB:‖1-p₀‖≤2:=by calc
    _≤‖(1:ℂ)‖+‖p₀‖:=norm_sub_le _ _
    _≤2:=by rw [norm_one];linarith
  let x:=p-p₀;let a:=U-m;let b:=V-m
  have hx:‖x‖≤δ:=hp
  have ha:‖a‖≤δ:=hU
  have hb:‖b‖≤δ:=hV
  have f:((1-p₀)^2-m^2)-((1-p)^2-U*V)=2*(1-p₀)*x-x*x+m*(a+b)+a*b:=by dsimp [x,a,b];ring
  have c₁:‖2*(1-p₀)*x‖≤4*δ:=by
    rw [norm_mul,norm_mul];norm_num
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤2)) hx (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have c₂:‖x*x‖≤δ:=by rw [norm_mul];simpa only [one_mul] using mul_le_mul (hx.trans hδ₁) hx (norm_nonneg _) zero_le_one
  have c₃:‖m*(a+b)‖≤2*δ:=by
    rw [norm_mul]
    have h:‖a+b‖≤2*δ:=(norm_add_le _ _).trans (by linarith)
    simpa only [one_mul] using mul_le_mul hm h (norm_nonneg _) zero_le_one
  have c₄:‖a*b‖≤δ:=by rw [norm_mul];simpa only [one_mul] using mul_le_mul (ha.trans hδ₁) hb (norm_nonneg _) zero_le_one
  rw [f]
  calc
    _≤‖2*(1-p₀)*x-x*x+m*(a+b)‖+‖a*b‖:=norm_add_le _ _
    _≤(‖2*(1-p₀)*x-x*x‖+‖m*(a+b)‖)+‖a*b‖:=by linarith [norm_add_le (2*(1-p₀)*x-x*x) (m*(a+b))]
    _≤8*δ:=by linarith [norm_sub_le (2*(1-p₀)*x) (x*x)]
theorem lin_bound (U V p m p₀:ℂ) (B:ℝ) (hm:‖m‖≤1) (hc:‖p₀‖≤1)
    (hU:‖U‖≤B) (hV:‖V‖≤B) (hp:‖p‖≤B):
    ‖(1-2*p₀)*(p-p₀)+m*((U-m)+(V-m))‖≤5*(B+1):=by
  have hB:0≤B:=(norm_nonneg _).trans hU
  have h₁:‖1-2*p₀‖≤3:=by
    have h:=norm_sub_le (1:ℂ) (2*p₀)
    rw [norm_one,norm_mul] at h;norm_num at h;linarith
  have h₂:‖p-p₀‖≤B+1:=(norm_sub_le _ _).trans (by linarith)
  have h₃:‖(U-m)+(V-m)‖≤2*(B+1):=by
    linarith [norm_add_le (U-m) (V-m),norm_sub_le U m,norm_sub_le V m]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  linarith [mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num : (0:ℝ)≤3), mul_le_mul hm h₃ (norm_nonneg _) zero_le_one]
def budget (G:Graph N d) (η:ℝ) (m p₀:ℂ) (E:OrientedEdge G→Prop) (δ B:ℝ) (e:OrientedEdge G):ℝ:=
    if E e then 4*δ^2*probErr G η m p₀ e+128*δ^2*‖cavity G e η‖^2 else 25*(B+1)^2
theorem actual (G:Graph N d) (η:ℝ) (m h:ℂ) (δ B:ℝ) (hδ:0≤δ) (hδ₁:δ≤1)
    (hm:‖m‖≤1) (hh:‖h‖≤1) (E:OrientedEdge G→Prop)
    (Hg:∀e,E e→‖u G η e-m‖≤δ ∧ ‖v G η e-m‖≤δ ∧ ‖p G η e-(-m*h)‖≤δ)
    (Hb:∀e,¬E e→‖u G η e‖≤B ∧ ‖v G η e‖≤B ∧ ‖p G η e‖≤B) (e:OrientedEdge G):
    ‖rest G η m (-m*h) (treeD m h) E e‖^2≤budget G η m (-m*h) E δ B e:=by
  let p₀:=-m*h
  have hc:‖p₀‖≤1:=by
    simp only [p₀,norm_mul,norm_neg];simpa only [one_mul] using mul_le_mul hm hh (norm_nonneg _) zero_le_one
  by_cases he:E e
  · have hi:=Hg e he
    simp only [rest,budget,if_pos he]
    have hd:‖treeD m h-denom G η e‖≤8*δ:=by
      simpa only [treeD,denom,p₀,neg_mul,sub_neg_eq_add] using den_bound (u G η e) (v G η e) (p G η e) m p₀ δ hδ hδ₁ hm hc hi.1 hi.2.1 hi.2.2
    have h₁:=good_quad G η m p₀ e δ hi.1 hi.2.2
    have h₂:=pair (quad G η m p₀ e) ((treeD m h-denom G η e)*cavity G e η)
    rw [norm_mul,mul_pow] at h₂
    have h₃:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd 2) (sq_nonneg ‖cavity G e η‖)
    change ‖quad G η m p₀ e+(treeD m h-denom G η e)*cavity G e η‖^2≤4*δ^2*probErr G η m p₀ e+128*δ^2*‖cavity G e η‖^2
    nlinarith
  · have hi:=Hb e he
    simp only [rest,budget,if_neg he,norm_neg,lin]
    have hb:=lin_bound (u G η e) (v G η e) (p G η e) m p₀ B hm hc hi.1 hi.2.1 hi.2.2
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by ring)
theorem graph_bound (G:Graph N d) (η:ℝ) (hη:0<η) (hN:0<N) (hd:3≤d) (δ B:ℝ) (hδ:0≤δ) (hδ₁:δ≤1)
    (E:OrientedEdge G→Prop):
    let m:=Vu.DefectActualTreeCavityNormalization.center d η
    let h:=Vu.DefectKestenMcKayCavityGlue.g d η
    let p₀:=-m*h
    let C:=(1-2*p₀)*(((η:ℂ)*Complex.I)/(d:ℂ))+2*m
    (∀e,E e→‖u G η e-m‖≤δ ∧ ‖v G η e-m‖≤δ ∧ ‖p G η e-p₀‖≤δ)→
    (∀e,¬E e→‖u G η e‖≤B ∧ ‖v G η e‖≤B ∧ ‖p G η e‖≤B)→
    ‖𝔼 e:OrientedEdge G,cap G η E e‖^2≤8*(‖C‖^2*‖signal G η-m‖^2+(𝔼 e:OrientedEdge G,budget G η m p₀ E δ B e)):=by
  intro m h p₀ C hg hb
  have hm:=Vu.DefectActualHYMarkedDeletion.center_norm d η hd hη
  have hh:=Vu.DefectActualOldMarkedCavity.cavity_norm d η hd hη
  have hw:=mean_square G η hη hN (by omega) m h (Vu.DefectActualOldMarkedCavity.center_law d η hd hη)
    hh (tree_edge d η hη hd) E
  apply hw.trans
  exact mul_le_mul_of_nonneg_left (add_le_add_left (Finset.expect_le_expect
    (fun e _=>actual G η m h δ B hδ hδ₁ hm hh E hg hb e)) _) (by norm_num)
#print axioms graph_bound
#print axioms den_bound
#print axioms lin_bound
#print axioms actual
end Vu.DefectActualBondRemainder
