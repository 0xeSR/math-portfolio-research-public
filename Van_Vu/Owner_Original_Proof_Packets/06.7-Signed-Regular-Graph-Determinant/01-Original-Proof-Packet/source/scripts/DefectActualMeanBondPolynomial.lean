import scripts.DefectActualCappedEdgeMoment
import scripts.DefectActualConditionalSwitchDrift
import scripts.DefectActualOldMarkedCavity
/-! The second independent four-terminal graph-mean switching is not
necessary: its cavity numerator is the old full-entry quadratic polynomial.
Its entire linear part is exactly the original normalized trace, because
both endpoint diagonals have the same exact mean and the edge mean is
fixed by the resolvent row identity. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualOldMarkedCavity Vu.DefectActualTreeCavityNormalization Vu.DefectKestenMcKayCavityGlue
  Vu.DefectActualConditionalSwitchDrift Vu.DefectActualEdgeResolventMoments
  Vu.DefectActualCappedEdgeMoment Vu.DefectActualRegularSwitchLaw Vu.DefectActualWeightedCross
namespace Vu.DefectActualMeanBondPolynomial
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def quad (G:Graph N d) (η:ℝ) (m p₀:ℂ) (e:OrientedEdge G):ℂ:=
    (u G η e-m)*(v G η e-m)-(p G η e-p₀)^2
theorem center_zero (m h:ℂ) (hm:h*(1+m*h)=m):
    (-m*h)-(-m*h)^2+m*m=0:=by linear_combination -m*hm
theorem expand (G:Graph N d) (η:ℝ) (m p₀:ℂ) (h₀:p₀-p₀^2+m*m=0) (e:OrientedEdge G):
    cavityNumerator G η e=
      (1-2*p₀)*(p G η e-p₀)+m*((u G η e-m)+(v G η e-m))+quad G η m p₀ e:=by
  unfold cavityNumerator quad;linear_combination h₀
theorem mean (G:Graph N d) (η:ℝ) (hη:0<η) (hN:0<N) (hd:0<d) (m p₀:ℂ)
    (h₀:p₀-p₀^2+m*m=0) (hp:p₀=(1+((η:ℂ)*Complex.I)*m)/(d:ℂ)):
    (𝔼 e:OrientedEdge G,cavityNumerator G η e)=
      ((1-2*p₀)*(((η:ℂ)*Complex.I)/(d:ℂ))+2*m)*(signal G η-m)+
        (𝔼 e:OrientedEdge G,quad G η m p₀ e):=by
  haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  have hh:=diag_means G η hd
  have hq:(𝔼 e:OrientedEdge G,p G η e)=(1+((η:ℂ)*Complex.I)*signal G η)/(d:ℂ):=one_edge_mean G η hN hd hη
  simp_rw [expand G η m p₀ h₀]
  simp only [Finset.expect_add_distrib,←Finset.mul_expect,Finset.expect_sub_distrib,Fintype.expect_const]
  rw [hq,show (𝔼 e:OrientedEdge G,u G η e)=signal G η from hh.1,show (𝔼 e:OrientedEdge G,v G η e)=signal G η from hh.2,hp]
  ring
def probErr (G:Graph N d) (η:ℝ) (m p₀:ℂ) (e:OrientedEdge G):ℝ:=
    ‖v G η e-m‖^2+‖p G η e-p₀‖^2
theorem good_quad (G:Graph N d) (η:ℝ) (m p₀:ℂ) (e:OrientedEdge G) (δ:ℝ)
    (hu:‖u G η e-m‖≤δ) (hp:‖p G η e-p₀‖≤δ):
    ‖quad G η m p₀ e‖^2≤2*δ^2*probErr G η m p₀ e:=by
  let a:=u G η e-m;let b:=v G η e-m;let c:=p G η e-p₀
  have hδ:0≤δ:=(norm_nonneg _).trans hu
  have hh:‖a*b-c^2‖≤δ*‖b‖+δ*‖c‖:=by
    refine (norm_sub_le _ _).trans ?_;rw [norm_mul,norm_pow,pow_two]
    exact add_le_add (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have hw:=pow_le_pow_left₀ (norm_nonneg _) hh 2
  change ‖a*b-c^2‖^2≤2*δ^2*(‖b‖^2+‖c‖^2)
  exact hw.trans (by nlinarith [sq_nonneg (δ*‖b‖-δ*‖c‖)])
#print axioms expand
#print axioms mean
#print axioms good_quad
end Vu.DefectActualMeanBondPolynomial
