import scripts.DefectActualNativeOwnCavity
import scripts.DefectActualSameMateMean
import scripts.DefectActualNeighborLegWard
/-! Physical cut of an own remote edge in the retained root minor.
The mean-square estimate pays the original true (bounded) own-edge
score plus the single-ended root correction; it never replaces the
two ends of that edge by independent vertices. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualCappedEdgeMoment Vu.DefectActualPairedCompletion Vu.DefectActualSpectralLog
  Vu.DefectActualRegularSwitchLaw Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualSameMateMean Vu.DefectActualSameMateCut Vu.DefectActualRemoteRemainderMoment
namespace Vu.DefectActualPuncturedOwnLaw
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
local notation "I₀" =>((0,false):I 1)
local notation "I₁" =>((0,true):I 1)
theorem edge_eq (G:Graph N d) (e:OrientedEdge G) (η:ℝ):
    green (G.val.adjMatrix ℂ-edges (site e)) ((η:ℂ)*Complex.I) (site e I₀) (site e I₁)=cavity G e η:=by
  have hs:site e=edgeSite e:=by funext i;rcases i with ⟨u,b⟩;cases b <;> rfl
  have hf:edges (site e)=bond (edgeSite e):=by rw [hs];rfl
  have hM:spectralMatrix (G.val.adjMatrix ℂ-bond (edgeSite e)) ((η:ℂ)*Complex.I)=Vu.DefectActualSimpleSwitchRatio.shifted G η-bond (edgeSite e):=by
    change G.val.adjMatrix ℂ-bond (edgeSite e)-((η:ℂ)*Complex.I) • 1=G.val.adjMatrix ℂ-((η:ℂ)*Complex.I) • 1-bond (edgeSite e)
    abel
  rw [hf,green,cavity,hM];rfl
def cutScore (G:Graph N d) (T:Set (Fin N)) (η:ℝ) (E:OrientedEdge G→Prop) (e:OrientedEdge G):ℝ:=
  if he:keep T e then if E e then
    ‖green (principal G T-edges (keptF T e he)) ((η:ℂ)*Complex.I) (keptF T e he I₀) (keptF T e he I₁)‖^2 else 0 else 0
theorem actual (G:Graph N d) (hd:0<d) (T:Set (Fin N)) (η:ℝ) (hη:0<η) (m h:ℂ) (ε B C δ:ℝ)
    (hh:‖h‖≤1) (ht:h*(1+m*h)=m) (hε:0≤ε) (hs:ε≤1/16) (hB:0≤B)
    (hb:∀u v:T,‖((green (G.val.adjMatrix ℂ) ((η:ℂ)*Complex.I)).submatrix (Subtype.val : T→Fin N) (Subtype.val : T→Fin N))⁻¹ u v‖≤B)
    (hc:∀u:T,(green (G.val.adjMatrix ℂ) ((η:ℂ)*Complex.I) u.val u.val).im≤C)
    (E cap:OrientedEdge G→Prop) (hcap:∀e,E e→cap e)
    (hleg:∀e,E e→∀k:I 1,∀u:T,‖green (G.val.adjMatrix ℂ) ((η:ℂ)*Complex.I) (site e k) u.val‖≤δ)
    (ho:∀e,E e→∀a b,‖green (G.val.adjMatrix ℂ) ((η:ℂ)*Complex.I) (site e a) (site e b)-K₀ m h a b‖≤ε)
    (hp:∀e,E e→∀a b,‖maskedDeletedGreen (G.val.adjMatrix ℂ) T ((η:ℂ)*Complex.I) (site e a) (site e b)-K₀ m h a b‖≤ε):
    (𝔼 e:OrientedEdge G,cutScore G T η E e)≤2*(𝔼 e:OrientedEdge G,if cap e then ‖cavity G e η‖^2 else 0)+
      663552*((Fintype.card (T×T):ℝ)^2*B^2*δ^2*(C/η)/(N:ℝ)):=by
  let z:=(η:ℂ)*Complex.I
  have hzim:z.im=η:=by simp [z,Complex.mul_im]
  have hv:=Vu.DefectActualSameMateMean.actual G hd T z m h (hzim.symm ▸ hη) ε B C δ hh ht hε hs hB hb hc E I₀ I₁ hleg ho hp
  rw [hzim] at hv
  let F:=fun e:OrientedEdge G=>if cap e then ‖cavity G e η‖^2 else 0
  have hF(e:OrientedEdge G):0≤F e:=by unfold F;split <;> positivity
  have hrow(e:OrientedEdge G):cutScore G T η E e≤2*F e+2*Vu.DefectActualSameMateMean.score G T z E I₀ I₁ e:=by
    by_cases he:keep T e
    · by_cases hE:E e
      · simp only [F,cutScore,Vu.DefectActualSameMateMean.score,dif_pos he,if_pos hE,if_pos (hcap e hE)]
        rw [←edge_eq G e η];exact Vu.DefectActualPuncturedCrossMoment.square_add _ _
      · simp only [cutScore,Vu.DefectActualSameMateMean.score,dif_pos he,if_neg hE,mul_zero,add_zero]
        exact mul_nonneg (by norm_num) (hF e)
    · simp only [cutScore,Vu.DefectActualSameMateMean.score,dif_neg he,mul_zero,add_zero]
      exact mul_nonneg (by norm_num) (hF e)
  have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun e _=>hrow e)
  rw [Finset.expect_add_distrib,←Finset.mul_expect,←Finset.mul_expect] at hw
  exact hw.trans (add_le_add_left ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)) _)
#print axioms edge_eq
#print axioms actual
end Vu.DefectActualPuncturedOwnLaw
