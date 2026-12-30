import GilbertDPWork
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198CompilerSize
open GilbertQ3 GilbertTreeCompiler GilbertBagCompiler GilbertTreeToPlan GilbertDPSize
open Lean.Grind
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem treeN_positive {u v : V} (t : Tree V u v) : 0<treeN t := by
  induction t <;> simp_all [treeN] <;> omega

theorem literal_expand_count (N : List V) (z : V) {u v : V} (t : Tree V u v)
    (e : Expansion V u v) (h : expandTree N z t=some e) : treeN e.tree=treeN t+2 := by
  induction t with
  | tip a b=>
    unfold expandTree at h
    split at h
    · have hh:=Option.some.inj h
      subst e
      rfl
    · contradiction
  | par l r ih iq=>
    unfold expandTree at h
    cases hl:expandTree N z l with
    | some el=>
      simp [hl] at h
      subst e
      simp only [treeN]
      have hh:=ih el hl
      omega
    | none=>
      cases hr:expandTree N z r with
      | none=>simp [hl,hr] at h
      | some er=>
        simp [hl,hr] at h
        subst e
        simp only [treeN]
        have hh:=iq er hr
        omega
  | ser l r ih iq=>
    unfold expandTree at h
    cases hl:expandTree N z l with
    | some el=>
      simp [hl] at h
      subst e
      simp only [treeN]
      have hh:=ih el hl
      omega
    | none=>
      cases hr:expandTree N z r with
      | none=>simp [hl,hr] at h
      | some er=>
        simp [hl,hr] at h
        subst e
        simp only [treeN]
        have hh:=iq er hr
        omega

def stateLeaves : State V→Nat
| .empty=>0
| .single _=>0
| .full t=>treeN t

theorem introduce_size (K : List V) (s : State V) (z : V) (r : State V)
    (h : introduce K s z=some r) : stateLeaves r≤stateLeaves s+2 := by
  unfold introduce at h
  by_cases hc:containsV s z=true
  · simp [hc] at h
    subst r;omega
  · simp only [hc,Bool.false_eq_true,if_false] at h
    cases s with
    | empty=>simp at h;subst r;simp [stateLeaves]
    | single u=>simp at h;subst r;simp [stateLeaves,treeN]
    | full t=>
      cases he:expandTree (K.filter (containsV (.full t))) z t with
      | none=>simp [he] at h
      | some e=>
        simp [he] at h
        subst r
        unfold stateLeaves
        exact Nat.le_of_eq (literal_expand_count _ _ _ _ he)

theorem process_size (K W : List V) (s r : State V) (h : process K W s=some r) :
    stateLeaves r≤stateLeaves s+2*W.length := by
  induction W generalizing s with
  | nil=>simp [process] at h;subst r;simp
  | cons z W ih=>
    unfold process at h
    cases hi:introduce K s z with
    | none=>simp [hi] at h
    | some s'=>
      simp [hi] at h
      have h1:=introduce_size K s z s' hi
      have h2:=ih s' h
      simp only [List.length_cons]
      omega

def bagEntries : List (List V)→Nat
| []=>0
| K::L=>K.length+bagEntries L

theorem compile_size (L : List (List V)) (s : State V) (h : compileBags L=some s) :
    stateLeaves s≤2*bagEntries L := by
  induction L generalizing s with
  | nil=>simp [compileBags] at h;subst s;simp [stateLeaves,bagEntries]
  | cons K L ih=>
    unfold compileBags at h
    cases hs:compileBags L with
    | none=>simp [hs] at h
    | some s'=>
      simp [hs] at h
      have h1:=ih s' hs
      have h2:=process_size K K s' s h
      simp only [bagEntries]
      omega

omit [DecidableEq V] in
theorem bag_entries_bound (L : List (List V)) (B : Nat) (h : ∀ K∈L,K.length≤B) :
    bagEntries L≤B*L.length := by
  induction L with
  | nil=>simp [bagEntries]
  | cons K L ih=>
    have hK:=h K (by simp)
    have hL:=ih (fun J hJ=>h J (by simp [hJ]))
    simp only [bagEntries,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

omit [DecidableEq V] in
theorem toPlan_leaves (adj : V→V→Bool) (w : V→V→Nat) {u v : V} (t : Tree V u v) :
    GilbertIntervalConnection.leaves (toPlan adj w t)=treeN t := by
  induction t with
  | tip a b=>simp [toPlan,treeN];split <;> rfl
  | par l r ih iq|ser l r ih iq=>simp [toPlan,treeN,GilbertIntervalConnection.leaves,ih,iq]

omit [DecidableEq V] in
theorem toEdges_size (adj : V→V→Bool) {u v : V} (t : Tree V u v) :
    (toEdges adj t).length≤treeN t := by
  induction t with
  | tip a b=>simp [toEdges,treeN];split <;> simp
  | par l r ih iq|ser l r ih iq=>simp [toEdges,treeN];omega

omit [DecidableEq V] in
theorem toPlan_weights (adj : V→V→Bool) (w : V→V→Nat) {u v : V} (t : Tree V u v) (W : Nat)
    (h : ∀ e∈toEdges adj t,w e.1 e.2≤W) : AllWeightsLe W (toPlan adj w t) := by
  induction t with
  | tip a b=>
    by_cases he:adj a b=true
    · simp [toPlan,he,AllWeightsLe]
      exact h (a,b) (by simp [toEdges,he])
    · simp [toPlan,he,AllWeightsLe]
  | par l r ih iq|ser l r ih iq=>
    constructor
    · exact ih (fun e he=>h e (List.mem_append_left _ he))
    · exact iq (fun e he=>h e (List.mem_append_right _ he))

theorem compiled_expression_resource_bound (L : List (List V)) (adj : V→V→Bool) (w : V→V→Nat)
    {u v : V} (t : Tree V u v) (h : compileBags L=some (State.full t))
    (hSize : ∀ K∈L,K.length≤3) :
    let p:=toPlan adj w t
    let E:=toEdges adj t
    GilbertIntervalConnection.leaves p≤6*L.length ∧ E.length≤GilbertIntervalConnection.leaves p := by
  have ht:=compile_size L (.full t) h
  have hB:=bag_entries_bound L 3 hSize
  change treeN t≤2*bagEntries L at ht
  dsimp
  rw [toPlan_leaves]
  exact ⟨by omega,toEdges_size adj t⟩

#print axioms treeN_positive
#print axioms literal_expand_count
#print axioms introduce_size
#print axioms process_size
#print axioms compile_size
#print axioms bag_entries_bound
#print axioms toPlan_leaves
#print axioms toEdges_size
#print axioms toPlan_weights
#print axioms compiled_expression_resource_bound
end R198CompilerSize

