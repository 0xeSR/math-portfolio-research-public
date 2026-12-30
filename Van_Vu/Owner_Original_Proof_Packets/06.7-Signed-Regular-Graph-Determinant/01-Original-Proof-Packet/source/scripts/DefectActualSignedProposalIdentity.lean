import scripts.DefectActualRegularSwitchLaw
import GeneralizedBulk.Graph.ExteriorSwitching
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw GeneralizedBulk.Graph
namespace Vu.DefectActualSignedHHWSwitch
variable {N d:ℕ}
def z (s:EdgePairState N d):Vu.DefectUniformGraphEndpoint.RegularGraph N d:=⟨s.val.1,s.property.1⟩
def pairs(N d:ℕ):EdgePairState N d≃Proposal N d where
 toFun s:=⟨(z s,((s.val.2 0,s.val.2 1),(s.val.2 2,s.val.2 3))),s.property.2⟩
 invFun s:=⟨((graphOf s).val,![a s,b s,c s,e s]),(graphOf s).property,s.property⟩
 left_inv s:=by
   apply Subtype.ext
   change (s.val.1,![s.val.2 0,s.val.2 1,s.val.2 2,s.val.2 3])=s.val
   have h:![s.val.2 0,s.val.2 1,s.val.2 2,s.val.2 3]=s.val.2:=by funext i;fin_cases i <;> rfl
   rw [h]
 right_inv s:=by cases s with | mk x hx=>rcases x with ⟨g,⟨⟨a,b⟩,⟨c,e⟩⟩⟩;rfl
theorem admissible(s:EdgePairState N d):Admissible (pairs N d s)↔Accepted s:=by
 let p:=s.val.2
 change LocalLaw.SimpleSwitchingAdmissible s.val.1 (p 0) (p 1) (p 2) (p 3) ↔ Function.Injective p ∧ ¬s.val.1.Adj (p 0) (p 3) ∧ ¬s.val.1.Adj (p 2) (p 1)
 constructor
 · rintro ⟨a,b,c,d,e,f,_,_,g,h⟩
   refine ⟨?_,g,fun H=>h H.symm⟩
   intro i j hij
   fin_cases i <;> fin_cases j <;> simp_all
 · rintro ⟨h,a,b⟩
   exact ⟨h.ne (by decide),h.ne (by decide),h.ne (by decide),h.ne (by decide),h.ne (by decide),h.ne (by decide),s.property.2.1,s.property.2.2,a,fun H=>b H.symm⟩
theorem same_toggle(s:EdgePairState N d)(hs:Accepted s):
 switchGraph s.val.1 s.val.2=LocalLaw.simpleSwitch s.val.1 (s.val.2 0) (s.val.2 1) (s.val.2 2) (s.val.2 3):=by
 let p:=s.val.2;let A:=LocalLaw.switchingRemoved (p 0) (p 1) (p 2) (p 3);let B:=LocalLaw.switchingAdded (p 0) (p 1) (p 2) (p 3)
 have h:= (admissible s).mpr hs
 apply SimpleGraph.ext;funext i j;apply propext
 have mask:(cycleMask p).Adj i j↔A.Adj i j ∨ B.Adj i j:=by
   by_cases hj:i=j
   · subst j;simp
   · simp only [cycleMask,SimpleGraph.fromRel_adj,cycleRelation,A,B,LocalLaw.switchingRemoved,LocalLaw.switchingAdded,SimpleGraph.sup_adj,SimpleGraph.edge_adj,hj,not_false_eq_true,true_and,and_true]
     simp only [ne_eq,hj,not_false_eq_true,true_and,and_true,and_comm,or_comm,or_left_comm,or_assoc]
 have hR:A.Adj i j→s.val.1.Adj i j:=fun hx=>(show A≤s.val.1 from h.removed_le) hx
 have hB:B.Adj i j→¬s.val.1.Adj i j:=by
   intro H G
   have hh:(s.val.1⊓B).Adj i j:=⟨G,H⟩
   have he:s.val.1⊓B=⊥:=disjoint_iff.mp h.added_disjoint
   rw [he] at hh;exact hh
 rw [switchGraph_adj]
 change (s.val.1.Adj i j ∧ ¬(cycleMask p).Adj i j ∨ (cycleMask p).Adj i j ∧ ¬s.val.1.Adj i j) ↔ (s.val.1.Adj i j ∧ ¬A.Adj i j) ∨ B.Adj i j
 rw [mask];tauto
theorem switched(s:EdgePairState N d):z (proposalSwitch s)=graphOf (switchEquiv N d (fun _=>True) (pairs N d s)):=by
 have hT:switchEquiv N d (fun _=>True) (pairs N d s)=rawFlip (pairs N d s):=by
   change restrictedFlip rawFlip (fun _=>True) (pairs N d s)=_
   simp [restrictedFlip]
 rw [hT]
 by_cases hs:Accepted s
 · have hh:Admissible (pairs N d s):=(admissible s).mpr hs
   rw [proposalSwitch,dif_pos hs,rawFlip,dif_pos hh]
   apply Subtype.ext;exact same_toggle s hs
 · have hh:¬Admissible (pairs N d s):=fun h=>hs ((admissible s).mp h)
   rw [proposalSwitch,dif_neg hs,rawFlip,dif_neg hh];rfl
theorem neState (hn:0<N)(hd:0<d)[hG:Nonempty (Vu.DefectUniformGraphEndpoint.RegularGraph N d)]:Nonempty (EdgePairState N d):=by
 obtain ⟨g⟩:=hG
 have he:Nonempty (OrientedEdge g):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];exact Nat.mul_pos hn hd)
 obtain ⟨l⟩:=he;exact ⟨(pairs N d).symm ((proposalEquiv N d).symm ⟨g,l,l⟩)⟩
#print axioms switched
end Vu.DefectActualSignedHHWSwitch
