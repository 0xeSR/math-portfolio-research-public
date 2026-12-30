import scripts.DefectActualMarkedStarGeometry
import scripts.DefectActualOldCapWardBound
import scripts.DefectActualCappedEdgeMoment
/-! The actual ordinary two-edge proposal only needs tree and separation
at its two tail vertices. Both heads, the 4x4 old covariance neighborhood
and full admissibility then follow. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualMarkedStarGeometry Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization
  Vu.DefectActualHYMarkedDeletion Vu.DefectActualOldMarkedCavity Vu.DefectActualPairedEntryCap
  Vu.DefectActualRegularSwitchLaw Vu.DefectActualOldOnlyWard Vu.DefectActualOldCapWardBound
  Vu.DefectActualSpectralLog Vu.DefectActualSimpleSwitchRatio
namespace Vu.DefectActualOrdinaryHYGeometry
variable {N d:ℕ}
local notation "sw" => Vu.DefectActualPairedEntryCap.swap
def pairOK (G:SimpleGraph (Fin N)) (r:ℕ) (x y:Fin N):Prop:=
  (graphBall G x (r+2)).IsTree ∧ (graphBall G y (r+2)).IsTree ∧ ((4*r+5:ℕ):ℕ∞)<G.edist x y
def tailv (s:Proposal N d) (i:Fin 2):Fin N:=if i=0 then a s else c s
theorem old_adj (s:Proposal N d) : (graphOf s).val.Adj (a s) (b s) ∧ (graphOf s).val.Adj (c s) (e s):=s.property
theorem step (s:Proposal N d) (i:Vu.DefectActualPairedEntryCap.I 2):
    (graphOf s).val.edist (tailv s i.1) (v₂ s i)≤1:=by
  rcases i with ⟨u,b⟩;fin_cases u <;> cases b <;>
    simp [tailv,v₂,SimpleGraph.edist_eq_one_iff_adj.mpr (old_adj s).1,SimpleGraph.edist_eq_one_iff_adj.mpr (old_adj s).2]
theorem mates (s:Proposal N d) (i:Vu.DefectActualPairedEntryCap.I 2):
    (graphOf s).val.Adj (v₂ s i) (v₂ s (sw i)):=by
  rcases i with ⟨u,k⟩;fin_cases u <;> cases k <;>
    simp [v₂,Vu.DefectActualPairedEntryCap.swap,(old_adj s).1,(old_adj s).1.symm,(old_adj s).2,(old_adj s).2.symm]
theorem different (s:Proposal N d) (r:ℕ) (hp:pairOK (graphOf s).val r (a s) (c s))
    (i k:Vu.DefectActualPairedEntryCap.I 2) (h₀:i≠k) (h₁:sw i≠k):
    ((4*r+1:ℕ):ℕ∞)<(graphOf s).val.edist (v₂ s i) (v₂ s k):=by
  have hdiff:i.1≠k.1:=by
    rcases i with ⟨u,b⟩;rcases k with ⟨v,t⟩;intro hu;change u=v at hu;subst v
    cases b <;> cases t <;> first | exact h₀ rfl | exact h₁ rfl
  have hh:((4*r+5:ℕ):ℕ∞)<(graphOf s).val.edist (tailv s i.1) (tailv s k.1):=by
    by_cases hi:i.1=0
    · have hk:k.1≠0:=fun h'=>hdiff (hi.trans h'.symm)
      simpa [tailv,hi,hk] using hp.2.2
    · have hk:k.1=0:=by omega
      simp only [tailv,if_neg hi,if_pos hk];rw [SimpleGraph.edist_comm];exact hp.2.2
  exact shift_far _ r _ _ _ _ (step s i) (by rw [SimpleGraph.edist_comm];exact step s k) hh
theorem admissible (s:Proposal N d) (r:ℕ) (hp:pairOK (graphOf s).val r (a s) (c s)):Admissible s:=by
  have far (u v:Bool) : (1:ℕ∞)<(graphOf s).val.edist (v₂ s (0,u)) (v₂ s (1,v)):=by
    apply lt_of_le_of_lt _ (different s r hp (0,u) (1,v) (by simp) (by simp [Vu.DefectActualPairedEntryCap.swap]))
    exact_mod_cast (show 1≤4*r+1 by omega)
  have sep (u v:Bool) : v₂ s (0,u)≠v₂ s (1,v) ∧ ¬(graphOf s).val.Adj (v₂ s (0,u)) (v₂ s (1,v)):=by
    constructor
    · intro he;have h:=far u v;rw [he,SimpleGraph.edist_self] at h;exact (not_lt_of_ge zero_le_one) h
    · intro he;exact (not_lt_of_ge (SimpleGraph.edist_eq_one_iff_adj.mpr he).le) (far u v)
  exact ⟨(old_adj s).1.ne,(sep false false).1,(sep false true).1,(sep true false).1,
    (sep true true).1,(old_adj s).2.ne,(old_adj s).1,(old_adj s).2,(sep false true).2,(sep true false).2⟩
#print axioms admissible
theorem source_good (s:Proposal N d) (hd:3≤d) (η:ℝ) (hη:0<η)
    (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R) (hg:∀o,graphBallExcess (graphOf s).val o R≤1)
    (hp:pairOK (graphOf s).val r (a s) (c s)) (ε:ℝ)
    (he:∀i j,let G':LocalLaw.RegularGraph N d:=graphOf s
      ‖G'.G (param d η) i j-G'.P l (param d η) (semicircleRoot (param d η)) i j‖≤ε)
    (hsmall:err d r η ε≤1/16):oldClose s η (center d η) (Vu.DefectKestenMcKayCavityGlue.g d η):=by
  have trees(i:Vu.DefectActualPairedEntryCap.I 2):(graphBall (graphOf s).val (v₂ s i) (r+1)).IsTree:=by
    apply tree_move _ _ _ _ (step s i)
    change (graphBall (graphOf s).val (if i.1=0 then a s else c s) (r+2)).IsTree
    rcases i with ⟨u,k⟩;fin_cases u
    · exact hp.1
    · exact hp.2.1
  intro i j
  exact (actual_old (graphOf s) hd η hη (v₂ s) r l R hr hR hg trees (mates s) (different s r hp) ε
    (fun k v=>he _ _) i j).trans hsmall
#print axioms different
#print axioms source_good
end Vu.DefectActualOrdinaryHYGeometry
