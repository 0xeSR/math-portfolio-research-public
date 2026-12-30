import scripts.DefectActualMesoscopicPolynomialCost
import scripts.DefectActualMesoscopicPhysicalSecond
import scripts.DefectActualMesoscopicGraphStationarity
import scripts.DefectActualMesoscopicStationaryVariance
/-! An explicit finite graph-law contraction: the squared physical
branch tester is O(t^-2) times the sixth ordinary scalar moment on
the good graph set plus four times its complement probability. The
good set is not required to be invariant under physical switches. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualMesoscopicCompression Vu.DefectActualMesoscopicPhysicalEnergy
open Vu.DefectActualMesoscopicTrueResponse Vu.DefectActualMesoscopicRejection Vu.DefectActualMesoscopicRemovableTest
open Vu.DefectActualMesoscopicGraphStationarity Vu.DefectActualMesoscopicCenterBudget
open Vu.DefectActualMesoscopicRatioSlope Vu.DefectActualMesoscopicPhysicalSecond
open Vu.DefectMesoscopicQuadraticCenter Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualMesoscopicPhysicalContraction
variable {N d:ℕ}
theorem first(G:Graph N d)(η:ℝ)(hn:0<N)(hd:3≤d)(hη:0<η)(hη₁:η≤1)(v:ℝ)
 (hv:∀i j:Fin 4,(𝔼 s:Pair G,‖cen (ent G η i j) s‖^2)≤v):
 let μ:=signal G η;let m:=M μ
 ‖Bar (fun s=>g (Dtrue G η s))-g (D N d η μ)‖≤2*((2*(d:ℝ)+4)/N)+(6+180*m^2)*48*v:=by
 intro μ m;have h₀:0≤ m:=by dsimp [m,M];positivity
 have h:=center hn hd hη.le hη₁ μ
 have hb:=Vu.DefectActualMesoscopicConditionalBias.graph G η m hn (by omega) hη h₀ h.1 h.2.1
 have he:=Vu.DefectActualMesoscopicPhysicalEnergy.actual G η v hn (by omega) hη hv
 have hr:=Vu.DefectActualMesoscopicRejection.actual G η hn (by omega) hη
 apply (norm_sub_le_norm_sub_add_norm_sub _ (𝔼 s:Pair G,g (detₛ (X G η s) (Y G η s) (Z G η s))) _).trans;apply add_le_add hr _
 exact hb.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))
theorem actual [Nonempty (Graph N d)](η K:ℝ)(hn:0<N)(hd:3≤d)(hη:0<η)(hη₁:η≤1)(hK:1≤K)
 (C:Graph N d→Prop)[DecidablePred C](v b:Graph N d→ℝ)
 (hv:∀G,C G→∀i j:Fin 4,(𝔼 s:Pair G,‖cen (ent G η i j) s‖^2)≤v G)
 (hb:∀G,C G→∀i j:Fin 4,(𝔼 s:Pair G,‖Vu.DefectActualMesoscopicPhysicalSlope.physical G η i j s‖^2)≤b G)
 (hvt:∀G,C G→v G≤K*M (signal G η)/((N:ℝ)*η))(hbt:∀G,C G→b G≤K*M (signal G η)/((N:ℝ)*η))
 (hpt:∀G,C G→(2*(d:ℝ)+4)/N≤K*M (signal G η)/((N:ℝ)*η)):
 (𝔼 G:Graph N d,if C G then A₀ G η^2 else 0)≤
 300000000*K^2/((N:ℝ)*η)^2*(𝔼 G:Graph N d,if C G then M (signal G η)^6 else 0)+4*(𝔼 G:Graph N d,if C G then (0:ℝ) else 1):=by
 let t:=(N:ℝ)*η;let m:=fun G:Graph N d=>M (signal G η);let p:ℝ:=(2*(d:ℝ)+4)/N
 have ht:0<t:=mul_pos (Nat.cast_pos.mpr hn) hη
 have hM(G):1≤ m G:=by dsimp [m,M];linarith only [norm_nonneg (signal G η)]
 have hc(G)(hG:C G):=Vu.DefectActualMesoscopicPolynomialCost.actual (hM G) hK ht
   ((Finset.expect_nonneg (s:=Finset.univ) (fun (s:Pair G) _=>sq_nonneg ‖cen (ent G η 0 0) s‖)).trans (hv G hG 0 0))
   ((Finset.expect_nonneg (s:=Finset.univ) (fun (s:Pair G) _=>sq_nonneg ‖Vu.DefectActualMesoscopicPhysicalSlope.physical G η 0 0 s‖)).trans (hb G hG 0 0))
   (by dsimp [p];positivity:0≤p) (norm_nonneg (g (D N d η (start G η)))) (hvt G hG) (hbt G hG) (hpt G hG)
 let e:=fun G=>10000*K*(m G)^3;let k:=fun G=>3200*(m G)^3;let b₀:=fun G=>80000000*K*(m G)^6
 have hl(G)(hG:C G):‖L G η-(A₀ G η^2:ℝ)‖≤e G*A₀ G η/t:=by
   rw [bias];have h:= (first G η hn hd hη hη₁ (v G) (hv G hG)).trans (hc G hG).1
   exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by dsimp [e,A₀];ring)
 have hr(G)(hG:C G):‖Rhs G η‖≤k G*A₀ G η/t+b₀ G/t^2:=by
   have he:Rhs G η= -Bar (rhs G η):=by unfold Rhs Bar rhs;rw [←Finset.expect_neg_distrib];apply Finset.expect_congr rfl;intro s _;ring
   rw [he,norm_neg]
   exact (Vu.DefectActualMesoscopicPhysicalSecond.actual G η hn hd hη hη₁ (v G) (b G) (hv G hG) (hb G hG)).trans (hc G hG).2.1
 have h:=Vu.DefectActualMesoscopicStationaryVariance.actual C (fun G=>A₀ G η) e k b₀ (fun G=>L G η) (fun G=>Rhs G η) t ht (fun G=>norm_nonneg _) hl hr (fun G _=>absL G η) (fun G _=>absR G η) (Vu.DefectActualMesoscopicGraphStationarity.actual η hη)
 apply h.trans;rw [Finset.mul_expect,Finset.mul_expect,←Finset.expect_add_distrib]
 apply Finset.expect_le_expect;intro G _
 by_cases hG:C G
 · simp only [if_pos hG,mul_zero,add_zero]
   exact (div_le_div_of_nonneg_right (hc G hG).2.2 (sq_nonneg t)).trans_eq (by dsimp [m,t];ring)
 · simp only [if_neg hG,mul_zero,zero_add,mul_one,le_refl]
#print axioms actual
end Vu.DefectActualMesoscopicPhysicalContraction
