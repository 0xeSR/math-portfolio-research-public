import scripts.DefectActualBondGraphIdentity
import scripts.DefectActualPhysicalForcingBudget
import scripts.DefectActualOrdinaryHYGeometry
/-! Take the concrete eligibility predicate to be the original one-edge
tree event at its two ends. A single radius r+2 tree at the row vertex
controls the current edge and every incoming NB predecessor. On this
event the physical Schur inverse-product coefficient is at most one:
both reciprocal and offdiagonal receive their true source caps. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarDirectedRecurrence Vu.DefectActualPhysicalForcingBudget Vu.DefectActualBondSelfEnergy
  Vu.DefectActualBondGraphIdentity Vu.DefectActualRegularSwitchLaw Vu.DefectActualCappedEdgeMoment
  Vu.DefectActualPairedEntryCap Vu.DefectActualSameMateMean Vu.DefectActualMarkedStarGeometry
  Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps Vu.DefectActualTreeCavityNormalization
  Vu.DefectActualOldMarkedCavity Vu.DefectKestenMcKayCavityGlue
namespace Vu.DefectActualSourceDirectedCaps
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def T (G:Graph N d) (r:ℕ) (u v:Fin N):Prop:=
  G.val.Adj u v ∧ (graphBall G.val u (r+1)).IsTree ∧ (graphBall G.val v (r+1)).IsTree
theorem local_clean (G:Graph N d) (r:ℕ) (u v:Fin N) (huv:G.val.Adj u v)
    (ht:(graphBall G.val u (r+2)).IsTree):clean G (T G r) u v:=by
  have src:(graphBall G.val u (r+1)).IsTree:=tree_move G.val (r+1) u u (by simp) ht
  have nb(w:Fin N)(hw:G.val.Adj u w):(graphBall G.val w (r+1)).IsTree:=
    tree_move G.val (r+1) u w (SimpleGraph.edist_eq_one_iff_adj.mpr hw).le ht
  refine ⟨⟨huv,src,nb v huv⟩,?_⟩
  intro w hw
  have ha:G.val.Adj u w:=(G.val.mem_neighborFinset u w).mp (Finset.mem_of_mem_erase hw)
  exact ⟨ha.symm,nb w ha,src⟩
theorem mark_source (G:Graph N d) (r l R:ℕ) (η a C:ℝ) (hd:3≤d) (hη:0<η) (hr:r≤l) (hR:4*l+1≤R)
    (hg:∀o,graphBallExcess G.val o R≤1)
    (hp:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
    (e:OrientedEdge G) (ht:T G r e.1 e.2.val):
    OldGood G η (site e) r l R (error a C d N l (param d η)):=by
  have hz:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
  refine ⟨hr,hR,hg,?_,?_,?_,fun i j=>literal_pairs G hd a C l _ hz hp _ _⟩
  · rintro ⟨i,b⟩;cases b <;> first | exact ht.2.1 | exact ht.2.2
  · rintro ⟨i,b⟩;cases b <;> first | exact ht.1 | exact ht.1.symm
  · rintro ⟨i,b⟩ ⟨j,c⟩ h₀ h₁
    have hij:i=j:=Subsingleton.elim _ _;subst j
    cases b <;> cases c <;> first | exact False.elim (h₀ rfl) | exact False.elim (h₁ rfl)
theorem literal (G:Graph N d) (r l R:ℕ) (η a C:ℝ) (hd:3≤d) (hη:0<η) (hr:r≤l) (hR:4*l+1≤R)
    (hg:∀o,graphBallExcess G.val o R≤1)
    (hp:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)):
    let z:=(η:ℂ)*Complex.I
    let E:=err d r η (error a C d N l (param d η))
    let δ:=16*E
    let h:=g d η
    2*(2*E)≤1/2→2*δ≤‖h‖→
    (∀u v,T G r u v→‖diag G z u v-h‖≤δ) ∧
    (∀u v,T G r u v→‖cutR G z u v v u‖*‖(cutR G z u v v v)⁻¹‖≤1):=by
  intro z E δ h hsmall hlower
  have hw(u v:Fin N)(ht:T G r u v)(i j:I 1):
      let e:OrientedEdge G:=⟨u,⟨v,ht.1⟩⟩
      ‖cutR G z u v (site e i) (site e j)-(if i=j then h else 0)‖≤δ:=by
    let e:OrientedEdge G:=⟨u,⟨v,ht.1⟩⟩
    exact DefectActualBondGraphIdentity.model G e η hη hd r l R _ (mark_source G r l R η a C hd hη hr hR hg hp e ht) hsmall i j
  constructor
  · intro u v ht
    simpa only [if_true] using hw u v ht (0,false) (0,false)
  · intro u v ht
    let V:=cutR G z u v v v
    let b:=cutR G z u v v u
    have hv:‖V-h‖≤δ:=by simpa only [if_true] using hw u v ht (0,true) (0,true)
    have hb:‖b‖≤δ:=by
      simpa only [if_neg (by decide : ((0,true):I 1)≠(0,false)),sub_zero] using hw u v ht (0,true) (0,false)
    have hV:δ≤‖V‖:=by
      have he:=norm_sub_le V (V-h);rw [sub_sub_cancel] at he;linarith
    change ‖b‖*‖V⁻¹‖≤1;rw [norm_inv]
    calc
      _≤‖V‖*‖V‖⁻¹:=mul_le_mul_of_nonneg_right (hb.trans hV) (inv_nonneg.mpr (norm_nonneg _))
      _≤1:=by by_cases hh:‖V‖=0 <;> simp [hh]
theorem old_ok (G:Graph N d) (r l R:ℕ) (η a C:ℝ) (hd:3≤d) (hη:0<η) (hr:r≤l) (hR:4*l+1≤R)
    (hg:∀o,graphBallExcess G.val o R≤1)
    (hp:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
    (e:OrientedEdge G) (ht:T G r e.1 e.2.val) (hs:err d r η (error a C d N l (param d η))≤1/16):
    ownClose G e η (center d η) (g d η):=by
  have M:=mark_source G r l R η a C hd hη hr hR hg hp e ht
  have he:=actual_old G hd η hη (site e) r l R M.short M.long M.cycles M.trees M.adjacent M.far _ M.law
  intro i j
  exact (he i j).trans hs
#print axioms local_clean
#print axioms literal
#print axioms old_ok
end Vu.DefectActualSourceDirectedCaps
