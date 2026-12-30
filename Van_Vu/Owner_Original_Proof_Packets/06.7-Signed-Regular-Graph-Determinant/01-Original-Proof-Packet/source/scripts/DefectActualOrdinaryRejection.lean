import scripts.DefectActualOrdinaryTailBudget
import scripts.DefectActualOrdinaryFluxLimit
/-! Rejection cost for the actual single-edge cavity estimate. The
structural bad-set enters only at its switching boundary, not by its
unrestricted mass. Local loss has already been integrated. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualOrdinaryHYGeometry Vu.DefectActualOrdinaryTailBudget
  Vu.DefectActualBicyclicFlux Vu.DefectActualRegularSwitchLaw Vu.DefectUniformGraphEndpoint
  Vu.DefectActualCappedEdgeMoment Vu.DefectActualDeletedPairComparison
  Vu.DefectActualTwoSidedStarBudget Vu.DefectActualCommonStarScale Vu.DefectActualLocalStarScale
  Vu.DefectActualOrdinaryBoundaryFlux
namespace Vu.DefectActualOrdinaryRejection
variable {N d:ℕ}
def admiss {N d:ℕ} (R r:ℕ) (P:RegularGraph N d→Prop) (s:Proposal N d):Prop:=
  good R (graphOf s) ∧ P (graphOf s) ∧ pairOK (graphOf s).val r (a s) (c s)
theorem mass_mono {A:Type*} [Fintype A] (p q:A→Prop) (h:∀x,p x→q x):mass p ≤ mass q:=by
  apply Finset.expect_le_expect;intro x _
  by_cases hx:p x
  · simp [hx,h x hx]
  · simp only [if_neg hx];split <;> norm_num
theorem graph_marginal (hN:0<N) (hd:0<d) (P:RegularGraph N d→Prop):
    mass (fun s:Proposal N d=>P (graphOf s))=mass P:=by
  unfold mass
  rw [average_first hN hd (fun g _=>if P g then (1:ℝ) else 0)]
  apply Finset.expect_congr rfl;intro g _
  have he:0<Fintype.card (OrientedEdge g):=by rw [orientedEdge_card];positivity
  haveI:Nonempty (OrientedEdge g):=Fintype.card_pos_iff.mp he
  exact Fintype.expect_const _
theorem flip_indicator (p:Prop) [Decidable p] [Decidable (¬p)]:
    (if ¬p then (1:ℝ) else 0)=(if p then 0 else 1):=by by_cases h:p <;> simp [h]
def rawPerm (N d:ℕ):Equiv.Perm (Proposal N d):=(rawFlip_involutive N d).toPerm _
theorem raw_apply (s:Proposal N d):rawPerm N d s=rawFlip s:=rfl
theorem moved_raw (s:Proposal N d):moved (fun _:Proposal N d=>True) s=graphOf (rawFlip s):=by
  change graphOf (restrictedFlip rawFlip (fun _=>True) s)=_
  simp [restrictedFlip]
theorem flux_eq (R:ℕ):
    mass (fun s:Proposal N d=>good R (graphOf s) ∧ ¬good R (graphOf (rawPerm N d s)))=
      Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True):=by
  unfold mass Vu.DefectActualOrdinaryFluxLimit.flux
  apply Finset.expect_congr rfl;intro s _
  simp only [raw_apply,moved_raw]
  by_cases h:good R (graphOf s) ∧ ¬good R (graphOf (rawFlip s)) 
  · simp only [if_pos h]
  · simp only [if_neg h]
theorem local_le (γ η:ℝ) (hN:0<N) (hd:0<d):
    mass (fun s:Proposal N d=>¬pairOK (graphOf s).val (radius d γ η) (a s) (c s))≤bad N d 1 γ η:=by
  refine le_trans ?_ (actual_ordinary N d γ η hN hd)
  apply Finset.expect_le_expect;intro s _
  unfold fail
  exact (@flip_indicator _ (Classical.propDecidable _) (Classical.propDecidable _)).le
theorem rejection_event (R r:ℕ) (P:RegularGraph N d→Prop)
    (cap:(g:RegularGraph N d)→OrientedEdge g→Prop) (hc:∀g e,cap g e→ good R g) (s:Proposal N d)
    (h0:cap (graphOf s) (firstEdge s) ∧ ¬guard (admiss R r P) s):
    good R (graphOf s) ∧ ¬((P (graphOf s) ∧ pairOK (graphOf s).val r (a s) (c s)) ∧
       admiss R r P (rawPerm N d s)):=by
  rw [raw_apply]
  exact ⟨hc _ _ h0.1,fun he=>h0.2 ⟨admissible s r he.1.2,⟨hc _ _ h0.1,he.1⟩,he.2⟩⟩
theorem combine (a b x y z X Y Z:ℝ) (h₁:a≤b) (h₂:b≤2*x+2*y+z)
    (hx:x=X) (hy:y≤Y) (hz:z=Z):a≤2*X+2*Y+Z:=by linarith
set_option maxHeartbeats 750000 in
theorem actual_rejection (R:ℕ) (γ η:ℝ) (hN:0<N) (hd:0<d) (P:RegularGraph N d→Prop)
    (cap:(g:RegularGraph N d)→OrientedEdge g→Prop) (hc:∀g e,cap g e→ good R g):
    mass (fun s:Proposal N d=>cap (graphOf s) (firstEdge s) ∧ ¬guard (admiss R (radius d γ η) P) s)≤
      2*mass (fun g=>good R g ∧ ¬P g)+2*bad N d 1 γ η+
        Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True):=by
  let r:=radius d γ η
  let Ω:=fun s:Proposal N d=>good R (graphOf s)
  let S:=fun s:Proposal N d=>P (graphOf s)
  let L:=fun s:Proposal N d=>pairOK (graphOf s).val r (a s) (c s)
  have h:=joint (rawPerm N d) Ω S L
  have he : mass (fun s:Proposal N d=>cap (graphOf s) (firstEdge s) ∧ ¬guard (admiss R r P) s)≤
      mass (fun s=>Ω s ∧ ¬((S s ∧ L s) ∧ (Ω (rawPerm N d s) ∧ S (rawPerm N d s) ∧ L (rawPerm N d s)))):=by
    apply mass_mono;intro s hs;exact rejection_event R r P cap hc s hs
  have hspec:mass (fun s=>Ω s ∧ ¬S s)=mass (fun g=>good R g ∧ ¬P g):=graph_marginal hN hd (fun g:RegularGraph N d=>good R g ∧ ¬P g)
  have hl:mass (fun s=>¬L s)≤bad N d 1 γ η:=local_le γ η hN hd
  have hx:mass (fun s=>Ω s ∧ ¬Ω (rawPerm N d s))=Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True):=flux_eq R
  exact combine _ _ _ _ _ _ _ _ he h hspec hl hx
#print axioms flux_eq
#print axioms local_le
#print axioms rejection_event
#print axioms actual_rejection
end Vu.DefectActualOrdinaryRejection
