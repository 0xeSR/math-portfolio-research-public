import scripts.DefectActualCompactPhysicalEnergy
import scripts.DefectActualCompactSlopeCap
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualMesoscopicCompression Vu.DefectActualMesoscopicRejection
open Vu.DefectActualCompactPhysicalEnergy Vu.DefectActualCompactReversalRoot
open Vu.DefectMesoscopicQuadraticCenter Vu.DefectActualMesoscopicRemovableTest
open Vu.DefectActualCompactLinearTester Vu.DefectActualRegularSwitchLaw
open Vu.DefectActualWeightedCross Vu.DefectActualConditionalSwitchDrift Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualCompactPhysicalBias
variable {N d:ℕ}
def M(h:ℝ):ℝ:=3+4/h
theorem bounds (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d)(η h:ℝ)(hs:0<h)(hη:h≤η)(s:Pair G):
 ‖X G η s‖≤M h ∧ ‖Y G η s‖≤M h:=by
 have hp:=hs.trans_le hη
 have cap(i j:Fin N):‖resolvent G η i j‖≤1/h:=(Vu.DefectActualSpectralLog.shifted_inverse_entry_bound _ (Vu.DefectActualSpectralLog.shifted_adjacency_hermitian G) η hp i j).trans (one_div_le_one_div_of_le hs hη)
 have x₁:=norm_sub_le (1:ℂ) (p G η s.1);rw [norm_one] at x₁
 have x₂:=norm_sub_le (1-p G η s.1) (p G η s.2)
 have x₃:=norm_add_le (1-p G η s.1-p G η s.2) (C G η false true s.1 s.2)
 have x₄:=norm_add_le (1-p G η s.1-p G η s.2+C G η false true s.1 s.2) (C G η true false s.1 s.2)
 have hY:=norm_sub_le (u G η s.1+u G η s.2) (2*C G η false false s.1 s.2)
 rw [norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num] at hY
 have pp(e:OrientedEdge G):‖p G η e‖≤1/h:=cap e.1 e.2.val
 have uu(e:OrientedEdge G):‖u G η e‖≤1/h:=cap e.1 e.1
 have cc(i j:Bool):‖C G η i j s.1 s.2‖≤1/h:=cap _ _
 have hh4:4/h=4*(1/h):=by ring
 constructor
 · unfold M X;rw [hh4];linarith only [x₁,x₂,x₃,x₄,pp s.1,pp s.2,cc false true,cc true false]
 · unfold M Y;rw [hh4];have hy:=norm_add_le (u G η s.1) (u G η s.2)
   linarith only [hy,hY,uu s.1,uu s.2,cc false false]
theorem refBounds(d:ℕ)(η h:ℝ)(hd:3≤d)(hs:0<h)(hη:0<η):
 let a:ℂ:=bond d η;let b:=2*Vu.DefectActualCompactPhysicalEnergy.m d η
 detₛ a b b=1 ∧ ‖a‖≤1 ∧ ‖b‖≤2 ∧ 0≤M h ∧ 2≤M h:=by
 intro a b
 have hr:=refs d η hd hη
 have hu:((bond d η:ℂ))^2+4*(mu d η:ℂ)^2=1:=by exact_mod_cast unit d η hd hη
 have hm:=Vu.DefectActualHYMarkedDeletion.center_norm d η hd hη
 refine ⟨?_,?_,?_,by unfold M;positivity,by unfold M;linarith only [div_nonneg (by norm_num : (0:ℝ)≤4) hs.le]⟩
 · unfold detₛ;dsimp only [a,b];rw [hr.1];linear_combination (norm := (ring_nf;simp only [Complex.I_sq];ring)) hu
 · dsimp only [a];rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (centre d η hd hη).2.1]
   nlinarith only [unit d η hd hη,sq_nonneg (mu d η),sq_nonneg (bond d η-1)]
 · unfold b;rw [norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num];change 2*‖Vu.DefectActualTreeCavityNormalization.center d η‖≤2;linarith only [hm]
theorem bias(G:Vu.DefectUniformGraphEndpoint.RegularGraph N d)(η h:ℝ)(hd:3≤d)(hn:0<N)(hs:0<h)(hη:h≤η):
 let m':=Vu.DefectActualCompactPhysicalEnergy.m d η
 ‖(𝔼 s:Pair G,g (Dtrue G η s))-(-Complex.I*(Vu.DefectActualCompactReversalRoot.slope d η:ℂ)*(signal G η-m')+(4*(bond d η:ℂ)+8*m')*R0 (N:=N) (d:=d) η)‖≤
 2*((2*(d:ℝ)+4)/N)+(1+54*(M h)^2)*energyAt G η:=by
 intro m';have hp:=hs.trans_le hη
 let a:ℂ:=bond d η;let b:=2*m'
 have hr:=refs d η hd hp;have hb:=refBounds d η h hd hs hp
 have H:=Vu.DefectActualCompactLinearTester.physical_mean G η hn hd hp
 rw [←hr.1] at H
 rw [←H]
 apply (norm_sub_le_norm_sub_add_norm_sub _ (𝔼 s:Pair G,g (detₛ (X G η s) (Y G η s) (Z G η s))) _).trans
 apply add_le_add (Vu.DefectActualMesoscopicRejection.actual G η hn (by omega) hp) _
 rw [←Finset.expect_sub_distrib];apply (RCLike.norm_expect_le (K:=ℝ)).trans
 unfold energyAt;rw [hr.2];rw [Finset.mul_expect];apply Finset.expect_le_expect;intro s _
 exact point _ _ _ a b b (M h) hb.2.2.2.1 (bounds G η h hs hη s).1 (hb.2.1.trans (by linarith only [hb.2.2.2.2])) (bounds G η h hs hη s).2 (hb.2.2.1.trans hb.2.2.2.2) hb.1
#print axioms bounds
#print axioms refBounds
#print axioms bias
end Vu.DefectActualCompactPhysicalBias
