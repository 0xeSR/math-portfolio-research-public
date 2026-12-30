import scripts.DefectActualMeanBondInverse
import scripts.DefectActualPunctureWard
/-! Exact capped mean of the literal deleted-edge offdiagonal on a fixed
simple graph, by polynomial expansion of its numerator. The global
linear term is just the ordinary normalized trace; all remaining good
terms have a small local factor, and excluded edges appear only with
their first power of mass. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualOldMarkedCavity Vu.DefectActualTreeCavityNormalization Vu.DefectKestenMcKayCavityGlue
  Vu.DefectActualConditionalSwitchDrift Vu.DefectActualEdgeResolventMoments Vu.DefectActualMeanBondInverse
  Vu.DefectActualCappedEdgeMoment Vu.DefectActualRegularSwitchLaw Vu.DefectActualWeightedCross
  Vu.DefectActualMeanBondPolynomial
namespace Vu.DefectActualCappedBondMean
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def lin (G:Graph N d) (η:ℝ) (m p₀:ℂ) (e:OrientedEdge G):ℂ:=
   (1-2*p₀)*(p G η e-p₀)+m*((u G η e-m)+(v G η e-m))
def cap (G:Graph N d) (η:ℝ) (E:OrientedEdge G→Prop) (e:OrientedEdge G):ℂ:=
   if E e then cavity G e η else 0
def rest (G:Graph N d) (η:ℝ) (m p₀ D₀:ℂ) (E:OrientedEdge G→Prop) (e:OrientedEdge G):ℂ:=
   if E e then quad G η m p₀ e+(D₀-denom G η e)*cavity G e η else -lin G η m p₀ e
theorem actual (G:Graph N d) (η:ℝ) (hη:0<η) (hN:0<N) (hd:0<d) (m p₀ D₀:ℂ)
    (h₀:p₀-p₀^2+m*m=0) (hp:p₀=(1+((η:ℂ)*Complex.I)*m)/(d:ℂ)) (E:OrientedEdge G→Prop):
    D₀*(𝔼 e:OrientedEdge G,cap G η E e)=
      ((1-2*p₀)*(((η:ℂ)*Complex.I)/(d:ℂ))+2*m)*(signal G η-m)+(𝔼 e:OrientedEdge G,rest G η m p₀ D₀ E e):=by
  have hp1(e:OrientedEdge G):D₀*cap G η E e=lin G η m p₀ e+rest G η m p₀ D₀ E e:=by
    by_cases he:E e
    · simp only [cap,rest,if_pos he,lin];rw [sub_mul]
      linear_combination (expand G η m p₀ h₀ e)+(Vu.DefectActualMeanBondInverse.raw G η hη e)
    · simp [cap,rest,he]
  have hav:=mean G η hη hN hd m p₀ h₀ hp
  have pid(e:OrientedEdge G):cavityNumerator G η e=lin G η m p₀ e+quad G η m p₀ e:=expand G η m p₀ h₀ e
  simp_rw [pid] at hav
  rw [Finset.expect_add_distrib] at hav
  rw [Finset.mul_expect];simp_rw [hp1];rw [Finset.expect_add_distrib,add_right_cancel hav]
theorem jensen {ι:Type*} [Fintype ι] [Nonempty ι] (f:ι→ℂ):‖𝔼 e:ι,f e‖^2≤𝔼 e:ι,‖f e‖^2:=by
  have h:0<(Fintype.card ι:ℝ):=by exact_mod_cast Fintype.card_pos
  simp only [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,div_pow]
  apply (div_le_div_iff₀ (pow_pos h 2) h).mpr
  have ha:=mul_le_mul_of_nonneg_right (Vu.DefectActualPunctureWard.square_sum _ f) h.le
  exact ha.trans_eq (by ring)
theorem pair (a b:ℂ):‖a+b‖^2≤2*(‖a‖^2+‖b‖^2):=by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans (by nlinarith [sq_nonneg (‖a‖-‖b‖)])
theorem mean_square (G:Graph N d) (η:ℝ) (hη:0<η) (hN:0<N) (hd:0<d) (m h:ℂ)
    (hm:h*(1+m*h)=m) (hh:‖h‖≤1) (hp:-m*h=(1+((η:ℂ)*Complex.I)*m)/(d:ℂ)) (E:OrientedEdge G→Prop):
    let p₀:=-m*h
    let D₀:=treeD m h
    let C:=(1-2*p₀)*(((η:ℂ)*Complex.I)/(d:ℂ))+2*m
    ‖𝔼 e:OrientedEdge G,cap G η E e‖^2≤
      8*(‖C‖^2*‖signal G η-m‖^2+(𝔼 e:OrientedEdge G,‖rest G η m p₀ D₀ E e‖^2)):=by
  intro p₀ D₀ C
  let A:=𝔼 e:OrientedEdge G,cap G η E e
  let R:=fun e=>rest G η m p₀ D₀ E e
  let S:=signal G η-m
  haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  have hd₀:D₀≠0:=by
    intro he;have ht:=tree_cancel m h hm;change D₀*(1-h^2)=1 at ht;rw [he,zero_mul] at ht;exact zero_ne_one ht
  have ha:D₀*A=C*S+(𝔼 e:OrientedEdge G,R e):=actual G η hη hN hd m p₀ D₀ (center_zero _ _ hm) hp E
  have he:A=D₀⁻¹*(C*S+(𝔼 e:OrientedEdge G,R e)):=by rw [←ha,←mul_assoc,inv_mul_cancel₀ hd₀,one_mul]
  change ‖A‖^2≤8*(‖C‖^2*‖S‖^2+_)
  rw [he,norm_mul,mul_pow]
  have h₁:=pow_le_pow_left₀ (norm_nonneg _) (tree_inv_cap m h hm hh) 2
  have h₂:=pair (C*S) (𝔼 e:OrientedEdge G,R e)
  rw [norm_mul,mul_pow] at h₂
  have h₃:‖C*S+(𝔼 e:OrientedEdge G,R e)‖^2≤2*(‖C‖^2*‖S‖^2+(𝔼 e:OrientedEdge G,‖R e‖^2)):=by linarith [jensen R]
  exact (mul_le_mul h₁ h₃ (sq_nonneg _) (by norm_num)).trans_eq (by ring)
#print axioms actual
#print axioms jensen
#print axioms mean_square
end Vu.DefectActualCappedBondMean
