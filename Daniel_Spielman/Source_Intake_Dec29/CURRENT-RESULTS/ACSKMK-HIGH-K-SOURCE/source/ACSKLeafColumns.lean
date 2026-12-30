import ACSKLeafLift
namespace ACSKGraph
open ACSK Finset
noncomputable section
variable {T:Type*} [Fintype T] [DecidableEq T]

def leafCol {P:ℕ} (h:T) (i:Fin P) : (T⊕Fin P)→ℝ
  | .inl a => if a=h then -1 else 0
  | .inr b => if b=i then 1 else 0

theorem source_leafCol {P:ℕ} (G:Graph T) (h:T) (k:ℕ) (S:Finset (Fin P)) (i:Fin P) (hi:i∉S) :
 sourceColumn (leafGraph G h k S) (.inr i)=leafCol h i := by
  funext x
  have ht : total (allGroups (leafGraph G h k S) (.inr i))=1 := by
    rw [allGroups,leaf_neigh _ _ _ _ _ hi]
    simp [grouped,total,leafGraph,hi]
  unfold sourceColumn; dsimp only; rw [ht]
  cases x <;> simp [leafCol,leafGraph,hi] <;> split_ifs <;> simp_all

theorem actual_leaf_fullStep {P:ℕ} (G:Graph T) (h:T) (k:ℕ) (S:Finset (Fin P)) (i:Fin P) (hi:i∉S)
    (cs:List ((T⊕Fin P)→ℝ)) :
  fullStep k (.inr i) ⟨leafGraph G h k S,cs⟩ = pureL ⟨leafGraph G h k (insert i S),leafCol h i::cs⟩ := by
  have he : updated (leafGraph G h k S) (.inr i) []=leafGraph G h k (insert i S) := by
    apply congrArg₂ Graph.mk <;> funext x y <;> cases x <;> cases y <;>
      simp [updated,leafGraph,fillW,fillC] <;> split_ifs <;> simp_all
  simp [fullStep,allGroups,leaf_neigh _ _ _ _ _ hi,grouped,starRecord,recordFills,mapL,pureL,he,source_leafCol _ _ _ _ _ hi]

def runLeaves {P:ℕ} (k:ℕ) : List (Fin P) → FullFactor (T⊕Fin P) → Law (FullFactor (T⊕Fin P))
| [],s => pureL s
| i::l,s => bindL (fullStep k (.inr i) s) (runLeaves k l)

theorem leafPrefix {P:ℕ} (G:Graph T) (h:T) (k:ℕ) (S:Finset (Fin P)) (l:List (Fin P))
    (hd:l.Nodup) (hf:∀i∈l,i∉S) (cs:List ((T⊕Fin P)→ℝ)) :
  runLeaves k l ⟨leafGraph G h k S,cs⟩ =
    pureL ⟨leafGraph G h k (l.toFinset∪S),(l.map (leafCol h)).reverse++cs⟩ := by
  induction l generalizing S cs with
  | nil => simp [runLeaves]
  | cons i l ih =>
    rw [runLeaves,actual_leaf_fullStep _ _ _ _ _ (hf i (by simp))]
    have hb : ∀j∈l,j∉insert i S := by
      intro j hj
      have hjn:=hf j (by simp [hj])
      have hij:= (List.nodup_cons.mp hd).1
      simp only [mem_insert,not_or]
      exact ⟨fun he=> hij (he ▸ hj),hjn⟩
    have hh:=ih (insert i S) (List.nodup_cons.mp hd).2 hb (leafCol h i::cs)
    simp [bindL,pureL,hh,Finset.union_insert,Finset.insert_union]

theorem allLeaves {P:ℕ} (G:Graph T) (h:T) (k:ℕ) :
  runLeaves k (univ:Finset (Fin P)).toList ⟨leafGraph G h k ∅,[]⟩ =
    pureL ⟨leafGraph G h k univ,(((univ:Finset (Fin P)).toList).map (leafCol h)).reverse⟩ := by
  simpa using leafPrefix G h k ∅ (univ:Finset (Fin P)).toList (Finset.nodup_toList _) (by simp) []

#print axioms actual_leaf_fullStep
#print axioms allLeaves
end
end ACSKGraph
