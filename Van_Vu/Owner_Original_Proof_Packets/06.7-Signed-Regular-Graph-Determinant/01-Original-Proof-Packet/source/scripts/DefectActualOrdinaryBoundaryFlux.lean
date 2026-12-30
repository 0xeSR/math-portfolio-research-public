import scripts.DefectActualBicyclicFluxLimit
import scripts.DefectActualDeletedPairComparison
/-! The simple 2-edge switch used by the log determinant ODE, including
its rejected proposals, has the additional bad-geometry boundary factor. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualBicyclicFlux Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualOrdinaryBoundaryFlux
variable {N d : ℕ}
def moved (q : Proposal N d→Prop) (s : Proposal N d):=graphOf (switchEquiv N d q s)

theorem changed (q : Proposal N d→Prop) (s : Proposal N d) (x y : Fin N)
    (hadj : (graphOf s).val.Adj x y) (hnew : ¬(moved q s).val.Adj x y) :
    (x=a s ∧ y=b s) ∨ (y=a s ∧ x=b s) ∨ (x=c s ∧ y=e s) ∨ (y=c s ∧ x=e s) := by
  change ¬(graphOf (restrictedFlip rawFlip q s)).val.Adj x y at hnew
  unfold restrictedFlip at hnew
  split at hnew
  · unfold rawFlip at hnew
    split at hnew
    · rename_i h
      change ¬(LocalLaw.simpleSwitch (graphOf s).val (a s) (b s) (c s) (e s)).Adj x y at hnew
      have hm : (LocalLaw.switchingRemoved (a s) (b s) (c s) (e s)).Adj x y := by
        by_contra hh
        exact hnew (Or.inl ⟨hadj,hh⟩)
      simp only [LocalLaw.switchingRemoved,SimpleGraph.sup_adj,SimpleGraph.edge_adj] at hm
      tauto
    · exact (hnew hadj).elim
  · exact (hnew hadj).elim

theorem proposal_real (F : Proposal N d→ℝ) :
    (𝔼 s,F s)=𝔼 g : RegularGraph N d,𝔼 l : OrientedEdge g,𝔼 r : OrientedEdge g,
      F ((proposalEquiv N d).symm ⟨g,l,r⟩) := by
  by_cases hg : Nonempty (RegularGraph N d)
  · letI:=hg
    apply Complex.ofReal_injective
    simpa only [Fintype.expect_eq_sum_div_card,Complex.ofReal_sum,Complex.ofReal_div,
      Complex.ofReal_natCast] using proposal_expect N d (fun s=>(F s:ℂ))
  · letI : IsEmpty (RegularGraph N d):=not_nonempty_iff.mp hg
    letI : IsEmpty (Proposal N d):=Function.isEmpty graphOf
    simp [Finset.expect]

theorem tail_hit (g : RegularGraph N d) (W : Finset (Fin N)) (hd : 0<d) :
    (𝔼 l : OrientedEdge g,if l.1∈W then (1:ℝ) else 0)=(W.card:ℝ)/(N:ℝ) := by
  have h:=Vu.DefectActualEdgeWard.one_endpoint_real g hd
    (fun v=>if v∈W then (1:ℝ) else 0) false
  simpa [Vu.DefectOrientedCovariance.endpoint,←Finset.sum_filter] using h

theorem compact_flux (R : ℕ) (q : Proposal N d→Prop) (hN : 0<N) (hd : 0<d) :
    (𝔼 s : Proposal N d,if good R (graphOf s) ∧ ¬good R (moved q s) then (1:ℝ) else 0)≤
      (2*((4*R+1:ℕ):ℝ)/(N:ℝ))*
        (𝔼 g : RegularGraph N d,if ¬good R g then (1:ℝ) else 0) := by
  let f:=fun s : Proposal N d=>if ¬good R (graphOf s) ∧ good R (moved q s) then (1:ℝ) else 0
  have hrev : (𝔼 s : Proposal N d,if good R (graphOf s) ∧ ¬good R (moved q s) then (1:ℝ) else 0)=
      𝔼 s,f s := by
    apply Fintype.expect_equiv (switchEquiv N d q)
    intro s
    change (if good R (graphOf s) ∧ ¬good R (moved q s) then _ else _)=
      if ¬good R (moved q s) ∧ good R (graphOf (restrictedFlip rawFlip q (restrictedFlip rawFlip q s))) then _ else _
    simp only [restrictedFlip_involutive rawFlip (rawFlip_involutive N d) q s,and_comm]
  rw [hrev,proposal_real,Finset.mul_expect]
  apply Finset.expect_le_expect
  intro g _
  let S:=fun l r : OrientedEdge g=>(proposalEquiv N d).symm ⟨g,l,r⟩
  by_cases hg : good R g
  · simp [f,hg,graphOf,proposalEquiv]
  · obtain ⟨W,hcard,hr⟩:=compact_repair R g
    let H:=fun l : OrientedEdge g=>if l.1∈W then (1:ℝ) else 0
    have hrow (l r : OrientedEdge g) : f (S l r)≤H l+H r := by
      by_cases ht : good R (moved q (S l r))
      · obtain ⟨v,hv,w,hw,hadj,hn⟩:=hr hg _ ht
        have hhit : l.1∈W ∨ r.1∈W := by
          rcases changed q (S l r) v w hadj hn with hvw|hvw|hvw|hvw
          · exact Or.inl (show l.1∈W from (show v=l.1 from hvw.1) ▸ hv)
          · exact Or.inl (show l.1∈W from (show w=l.1 from hvw.1) ▸ hw)
          · exact Or.inr (show r.1∈W from (show v=r.1 from hvw.1) ▸ hv)
          · exact Or.inr (show r.1∈W from (show w=r.1 from hvw.1) ▸ hw)
        change (if ¬good R g ∧ good R (moved q (S l r)) then _ else _)≤_
        rcases hhit with h|h <;> simp [H,h,hg,ht] <;> split <;> norm_num
      · change (if ¬good R g ∧ good R (moved q (S l r)) then _ else _)≤_
        simp only [ht,and_false,if_false];dsimp [H];split <;> split <;> norm_num
    have hp : 0<Fintype.card (OrientedEdge g):=by rw [orientedEdge_card];positivity
    letI : Nonempty (OrientedEdge g):=Fintype.card_pos_iff.mp hp
    have Hm : (𝔼 l,H l)=(W.card:ℝ)/(N:ℝ):=tail_hit g W hd
    rw [if_pos hg,mul_one]
    calc
      _ ≤ 𝔼 l : OrientedEdge g,(𝔼 r : OrientedEdge g,(H l+H r)) :=
        Finset.expect_le_expect (fun l _=>Finset.expect_le_expect (fun r _=>hrow l r))
      _ = 2*(W.card:ℝ)/(N:ℝ) := by
        simp only [Finset.expect_add_distrib,Fintype.expect_const,Hm];ring
      _ ≤ _ :=by gcongr
#print axioms compact_flux
end Vu.DefectActualOrdinaryBoundaryFlux
