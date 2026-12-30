import R200ExecutableReach
open Lean.Grind GilbertDemand R200Executable R200Cardinality R200Literal
set_option linter.unusedSectionVars false
namespace R200ExecutableRepair
variable {N M P:Nat}(G:DAG N M P)

def isMulticut (F:List (Fin M)):Bool :=
  (List.finRange P).all (fun i=> !(reachDec G F (G.s i) (G.t i)))

theorem isMulticut_correct (F:List (Fin M)):isMulticut G F=true↔multicut G F := by
  unfold isMulticut multicut
  rw [List.all_eq_true]
  constructor
  · intro h i hp
    have hb:=h i (List.mem_finRange _)
    rw [(reachDec_correct G F _ _).mpr hp] at hb
    contradiction
  · intro h i _
    cases hr:reachDec G F (G.s i) (G.t i)
    · rfl
    · exact False.elim (h i ((reachDec_correct G F _ _).mp hr))

def tightBool (F:List (Fin M))(u v:V N M P):Bool :=
  decide (rank u≤rank v) && reachDec G F (proj G u) (proj G v) &&
      decide (rank u=rank v→u=v)

theorem tightBool_correct (F:List (Fin M))(u v:V N M P):
    tightBool G F u v=true↔tight G F u v := by
  simp [tightBool, tight,reachDec_correct]
  grind

def penaltyBool (F:List (Fin M))(u v:V N M P):Nat :=
  if tightBool G F u v || tightBool G F v u then 0 else 1

theorem penaltyBool_correct (F:List (Fin M))(u v:V N M P):
    penaltyBool G F u v=penalty G F u v := by
  unfold penaltyBool penalty
  have he:(tightBool G F u v || tightBool G F v u)=true↔
      tight G F u v∨tight G F v u:=by simp [tightBool_correct]
  by_cases h:tight G F u v∨tight G F v u
  · rw [if_pos (he.mpr h),if_pos h]
  · rw [if_neg (fun h'=>h (he.mp h')),if_neg h]

def executableD (F:List (Fin M))(u v:V N M P):Nat :=
  gap (rank u) (rank v)+penaltyBool G F u v

theorem executableD_correct (F:List (Fin M))(u v:V N M P):
    executableD G F u v=D G F u v := by rw [executableD,penaltyBool_correct,D]

def executableW (F:List (Fin M))(e:E M P):Nat :=
  executableD G F (ends G e).1 (ends G e).2

def changedNat (F:List (Fin M)):List (E M P):=
  (edges M P).filter (fun e=>decide (executableW G F e≠weight G e))

theorem changedNat_mem (F:List (Fin M))(e:E M P):
    e∈changedNat G F↔executableW G F e≠weight G e := by
  simp [changedNat,edges_complete]

theorem executableW_unchanged {F:List (Fin M)}(h:multicut G F)(e:E M P)
    (he:e∉F.map E.arc):executableW G F e=weight G e := by
  unfold executableW
  rw [executableD_correct]
  cases e with
  | arc a=>exact D_arc G F a (fun ha=>he (List.mem_map.mpr ⟨a,ha,rfl⟩))
  | light i j=>exact D_light G F i j
  | heavy i j=>exact D_heavy G F h i j

theorem changedNat_budget {F:List (Fin M)}(h:multicut G F):
    (changedNat G F).length≤F.length := by
  have hn:(changedNat G F).Nodup:=List.Pairwise.filter _ (edges_nodup M P)
  have hs:changedNat G F⊆F.map E.arc := by
    intro e he
    apply Classical.byContradiction
    intro hh
    exact ((changedNat_mem G F e).mp he) (executableW_unchanged G h e hh)
  have hc:=List.Nodup.length_le_of_subset hn hs
  simpa using hc

theorem executableW_increase {F:List (Fin M)}(h:multicut G F)(e:E M P):
    weight G e≤executableW G F e := by
  unfold executableW
  rw [executableD_correct]
  cases e with
  | arc a=>exact D_ge_gap G F _ _
  | light i j=>rw [D_light];exact Nat.le_refl _
  | heavy i j=>rw [D_heavy G F h];exact Nat.le_refl _

theorem executableW_consistent (F:List (Fin M))(e:E M P)(L:List (E M P))
    (p:Walk G (ends G e).1 (ends G e).2 L):
    executableW G F e≤(L.map (executableW G F)).sum := by
  have hi:∀u v L,Walk G u v L→executableD G F u v≤(L.map (executableW G F)).sum := by
    intro u v L p
    induction p with
    | nil u=>rw [executableD_correct,D_zero];simp
    | @edge u v e he=>
      simp [executableW]
      rcases he with he|he
      · rw [he];simp
      · rw [he,executableD_correct,executableD_correct,D_symm];simp
    | @cat u v w L R p q hp hq=>
      rw [List.map_append,List.sum_append]
      have ht:D G F u w≤D G F u v+D G F v w:=D_tri G F u v w
      rw [←executableD_correct,←executableD_correct,←executableD_correct] at ht
      omega
  exact hi _ _ _ p

/-- Verified executable graph edge weights and repair after any multicut,
all integer costs and exact changed-edge budget. -/
theorem executable_repair (F:List (Fin M))(h:isMulticut G F=true):
    (∀e,0<executableW G F e∧weight G e≤executableW G F e) ∧
    (∀e L,Walk G (ends G e).1 (ends G e).2 L→executableW G F e≤(L.map (executableW G F)).sum) ∧
    (changedNat G F).length≤F.length := by
  have hc:multicut G F:=(isMulticut_correct G F).mp h
  refine ⟨fun e=>⟨?_,executableW_increase G hc e⟩,executableW_consistent G F,changedNat_budget G hc⟩
  exact Nat.lt_of_lt_of_le (weight_pos G e) (executableW_increase G hc e)

#print axioms executable_repair
#print axioms executableD_correct
end R200ExecutableRepair
