import scripts.DefectActualMesoscopicTrueResponse
import scripts.DefectActualMesoscopicRatioSlope
/-! Exact finite conditional-to-unconditional identity under the
original simple graph law. It is imposed before any height or cutoff
restriction. On exceptional graphs each side is uniformly bounded. -/
noncomputable section
open scoped BigOperators Classical ComplexConjugate
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualMesoscopicCompression
open Vu.DefectActualMesoscopicTrueResponse Vu.DefectActualMesoscopicRejection
open Vu.DefectActualMesoscopicScalarResponse Vu.DefectActualMesoscopicRemovableTest Vu.DefectActualMesoscopicRatioSlope
namespace Vu.DefectActualMesoscopicGraphStationarity
variable {N d:ℕ}
def A₀(G:Graph N d)(η:ℝ):ℝ:=‖g (D N d η (start G η))‖
def L(G:Graph N d)(η:ℝ):ℂ:=resp N d η (start G η)*Bar (fun s=>g (Dtrue G η s))
def Rhs(G:Graph N d)(η:ℝ):ℂ:=Bar (fun s=>(resp N d η (start G η)-resp N d η (finish G η s))*g (Dtrue G η s))
theorem absL(G:Graph N d)(η:ℝ):‖L G η‖≤1:=by
 unfold L resp;rw [norm_mul,norm_star]
 have hb:‖Bar (fun s=>g (Dtrue G η s))‖≤1:=by
   by_cases h:Nonempty (Pair G)
   · letI:=h;apply (RCLike.norm_expect_le (K:=ℝ)).trans
     apply (Finset.expect_le_expect (s:=Finset.univ) (fun s _=>bounded (Dtrue G η s))).trans_eq;exact Fintype.expect_const _
   · haveI:IsEmpty (Pair G):=not_nonempty_iff.mp h;simp [Bar,Fintype.expect_eq_sum_div_card]
 simpa only [one_mul] using mul_le_mul (bounded _) hb (norm_nonneg _) zero_le_one
theorem absR(G:Graph N d)(η:ℝ):‖Rhs G η‖≤2:=by
 by_cases h:Nonempty (Pair G)
 · letI:=h;apply (RCLike.norm_expect_le (K:=ℝ)).trans
   apply (Finset.expect_le_expect (s:=Finset.univ) (g:=fun _=>(2:ℝ)) _).trans_eq (Fintype.expect_const _)
   intro s _;rw [norm_mul];apply (mul_le_mul_of_nonneg_left (bounded _) (norm_nonneg _)).trans
   rw [mul_one];apply (norm_sub_le _ _).trans;unfold resp;rw [norm_star,norm_star]
   exact (add_le_add (bounded (D N d η (start G η))) (bounded (D N d η (finish G η s)))).trans_eq (by norm_num)
 · haveI:IsEmpty (Pair G):=not_nonempty_iff.mp h;simp [Rhs,Bar,Fintype.expect_eq_sum_div_card]
theorem bias(G:Graph N d)(η:ℝ):
 ‖L G η-(A₀ G η^2:ℝ)‖=A₀ G η*‖Bar (fun s=>g (Dtrue G η s))-g (D N d η (start G η))‖:=by
 let q:=g (D N d η (start G η))
 have he:(‖q‖^2:ℝ)=Complex.normSq q:=Complex.sq_norm q
 unfold L resp A₀;change ‖star q*_-((‖q‖^2:ℝ):ℂ)‖=‖q‖*_
 have hsq:((‖q‖^2:ℝ):ℂ)=star q*q:=by rw [he,←Complex.mul_conj];change q*star q=star q*q;ring
 rw [hsq,←mul_sub,norm_mul,norm_star]
set_option maxHeartbeats 600000 in
theorem avg_pair [Nonempty (Graph N d)](F:Proposal N d→ℂ):
 (𝔼 s:Proposal N d,F s)=𝔼 G:Graph N d,Bar (fun s:Pair G=>F (Vu.DefectActualMesoscopicRejection.prop G s)):=by
 apply (proposal_expect N d F).trans;apply Finset.expect_congr rfl;intro G _
 exact (prod_mean (fun s:Pair G=>F (Vu.DefectActualMesoscopicRejection.prop G s))).symm
theorem actual [Nonempty (Graph N d)](η:ℝ)(hη:0<η):
 2*(𝔼 G:Graph N d,L G η)=𝔼 G:Graph N d,Rhs G η:=by
 let f:=fun s:Proposal N d=>resp N d η (Vu.DefectActualEdgeResolventMoments.signal (graphOf s) η)
 have h:=Vu.DefectActualMesoscopicRemovableTest.physical (N:=N) (d:=d) (fun _=>True) η hη f
 change 2*(𝔼 s:Proposal N d,(f s*g (graphRatio (τ N d) graphOf η s)))=𝔼 s:Proposal N d,((f s-f (τ N d s))*g (graphRatio (τ N d) graphOf η s)) at h
 rw [avg_pair,avg_pair] at h
 have eq(G:Graph N d):Bar (fun s:Pair G=>f (Vu.DefectActualMesoscopicRejection.prop G s)*g (graphRatio (τ N d) graphOf η (Vu.DefectActualMesoscopicRejection.prop G s)))=L G η:=by
   change (𝔼 s:Pair G,resp N d η (start G η)*g (Dtrue G η s))=_
   rw [←Finset.mul_expect];rfl
 simpa only [eq] using h
#print axioms bias
#print axioms actual
end Vu.DefectActualMesoscopicGraphStationarity
