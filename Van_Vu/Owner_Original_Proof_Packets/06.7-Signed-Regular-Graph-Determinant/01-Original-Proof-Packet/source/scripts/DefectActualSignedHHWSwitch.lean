import scripts.DefectActualSignedProposalIdentity
import scripts.DefectActualSignedSwitchTransfer
import GeneralizedBulk.Graph.ExteriorSwitching
/-! Identify our iid uniform oriented-edge proposals and their actual
graph switch with the precise edgePairLaw/proposalSwitch used by HHW. -/
noncomputable section
open Filter MeasureTheory
open scoped BigOperators Classical Topology
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSignedSwitchCap Vu.DefectActualTwoSidedStarBudget
open GeneralizedBulk.Graph
namespace Vu.DefectActualSignedHHWSwitch
theorem actual(N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)[hG:∀n,Nonempty (Vu.DefectUniformGraphEndpoint.RegularGraph (N n) d)](u ε:ℝ)(hε:0<ε):
 Tendsto (fun n=>(edgePairLaw (N n) d).real {s|ε< ‖Vu.DefectLevyBridge.phase u (Vu.DefectUniformGraphEndpoint.realNormalized (N n) d (z (proposalSwitch s)))-Vu.DefectLevyBridge.phase u (Vu.DefectUniformGraphEndpoint.realNormalized (N n) d (z s))‖}) atTop (𝓝 0):=by
 apply (Vu.DefectActualSignedSwitchTransfer.mark N d hd hn hi u ε hε).congr;intro n
 let X:=Vu.DefectUniformGraphEndpoint.realNormalized (N n) d
 let P:=fun s:EdgePairState (N n) d=>ε< ‖Vu.DefectLevyBridge.phase u (X (z (proposalSwitch s)))-Vu.DefectLevyBridge.phase u (X (z s))‖
 haveI:Nonempty (EdgePairState (N n) d):=neState (Nat.zero_lt_one.trans (hn n)) (by omega)
 have twice:(𝔼 s:EdgePairState (N n) d,if P s then (1:ℝ) else 0)=(edgePairLaw (N n) d).real {s|P s}:=by
   let A:Set (EdgePairState (N n) d):={s|P s}
   have he:(fun s=>if P s then (1:ℝ) else 0)=A.indicator (fun _=>1):=by funext s;by_cases h:P s <;> simp [A,Set.indicator,h]
   rw [he,Fintype.expect_eq_sum_div_card,edgePairLaw]
   have h:=integral_finiteUniform_real (A.indicator (fun _=>1))
   rw [integral_indicator (Set.to_countable _).measurableSet,setIntegral_const] at h
   simp only [smul_eq_mul,mul_one] at h
   apply Eq.trans _ h.symm;ring
 apply Eq.trans _ twice;unfold mass
 apply (Fintype.expect_equiv (pairs (N n) d) _ _ _).symm
 intro s
 have hbefore:graphOf ((pairs (N n) d) s)=z s:=rfl
 simp only [P,X,switched,hbefore,T]
#print axioms actual
end Vu.DefectActualSignedHHWSwitch
