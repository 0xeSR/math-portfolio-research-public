import scripts.DefectActualStarBoundaryFlux
import scripts.DefectActualWeightedCross
/-! The potentially dangerous entry between the ends of a deleted old
edge is a genuine *cross-edge* entry in the alternate completion.
The two-point covariance permutation is proved on actual simple graphs,
not across graph sizes or for independent variables conditioned on acceptance. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualDeletedPairComparison
variable {N d : ℕ}
def deleted (s : Proposal N d) := (graphOf s).val \ LocalLaw.switchingRemoved (a s) (b s) (c s) (e s)

theorem deleted_same (s : Proposal N d) (h : Admissible s) :
    deleted (switchedProposal s h)=deleted s := by
  change LocalLaw.simpleSwitch (graphOf s).val (a s) (b s) (c s) (e s) \
    LocalLaw.switchingRemoved (a s) (e s) (c s) (b s)=_
  have hr : LocalLaw.switchingRemoved (a s) (e s) (c s) (b s)=
      LocalLaw.switchingAdded (a s) (b s) (c s) (e s) := by
    unfold LocalLaw.switchingRemoved LocalLaw.switchingAdded
    rw [SimpleGraph.edge_comm (c s) (b s)]
  have hd : Disjoint (deleted s) (LocalLaw.switchingAdded (a s) (b s) (c s) (e s)) :=
    h.added_disjoint.mono_left sdiff_le
  rw [hr,LocalLaw.simpleSwitch,sup_sdiff_distrib,sdiff_self,sup_bot_eq]
  exact hd.sdiff_eq_left

def guard (q : Proposal N d→Prop) (s : Proposal N d) : Prop :=
  Admissible s ∧ q s ∧ q (rawFlip s)

theorem guard_inv (q : Proposal N d→Prop) (s : Proposal N d) :
    guard q (rawFlip s)↔guard q s := by
  have hh : Admissible (rawFlip s)↔Admissible s := by
    by_cases h : Admissible s
    · simp only [rawFlip,dif_pos h];exact iff_of_true (switchedProposal_admissible s h) h
    · simp [rawFlip,h]
  simp only [guard,hh,(rawFlip_involutive N d) s]
  tauto

theorem old_is_cross (q : Proposal N d→Prop)
    (F : SimpleGraph (Fin N)→Fin N→Fin N→ℝ) :
    (𝔼 s : Proposal N d,if guard q s then F (deleted s) (a s) (b s) else 0)=
      𝔼 s : Proposal N d,if guard q s then F (deleted s) (a s) (e s) else 0 := by
  apply Fintype.expect_equiv ((rawFlip_involutive N d).toPerm _)
  intro s
  change _=(if guard q (rawFlip s) then F (deleted (rawFlip s)) (a (rawFlip s)) (e (rawFlip s)) else 0)
  simp only [guard_inv]
  by_cases hc : guard q s
  · have h:=hc.1
    simp only [if_pos hc,rawFlip,dif_pos h,deleted_same]
    rfl
  · simp [hc]

def deletedGreen (η : ℝ) (G : SimpleGraph (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  (G.adjMatrix ℂ-((η:ℂ)*Complex.I) • (1:Matrix (Fin N) (Fin N) ℂ))⁻¹

theorem actual_deleted_pair_ward (η : ℝ) (q : Proposal N d→Prop) (B : Proposal N d→ℝ)
    (hB : ∀ s,0≤B s)
    (hlocal : ∀ s,guard q s → ‖deletedGreen η (deleted s) (a s) (e s)‖^2≤B s) :
    (𝔼 s : Proposal N d,if guard q s then ‖deletedGreen η (deleted s) (a s) (b s)‖^2 else 0)≤
      𝔼 s : Proposal N d,B s := by
  rw [old_is_cross q (fun G u v=>‖deletedGreen η G u v‖^2)]
  apply Finset.expect_le_expect
  intro s _
  by_cases h : guard q s
  · simp only [if_pos h];exact hlocal s h
  · simp only [if_neg h];exact hB s

#print axioms deleted_same
#print axioms old_is_cross
#print axioms actual_deleted_pair_ward
end Vu.DefectActualDeletedPairComparison
