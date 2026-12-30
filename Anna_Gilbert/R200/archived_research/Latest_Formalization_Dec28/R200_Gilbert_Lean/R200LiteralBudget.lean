import R200Cardinality
open Lean.Grind GilbertDemand R200Edges R200Cardinality
set_option linter.unusedSectionVars false
namespace R200Literal

section Field
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast
variable {N M P:Nat}(G:DAG N M P)
noncomputable def changed (w:E M P→K):List (E M P) := by
  classical
  exact (edges M P).filter (fun e=>decide (w e≠(weight G e:K)))

theorem changed_mem (w:E M P→K)(e:E M P):
    e∈changed G w↔w e≠(weight G e:K) := by
  classical
  simp [changed, edges_complete]

theorem changed_nodup (w:E M P→K):(changed G w).Nodup := by
  classical
  unfold changed
  exact List.Pairwise.filter _ (edges_nodup M P)

def consistent (w:E M P→K):Prop :=
  ∀e L,Walk G (ends G e).1 (ends G e).2 L→w e≤walkCost w L

def valid (k:Nat)(w:E M P→K):Prop :=
  (∀e,0<w e)∧consistent G w∧(changed G w).length≤k

noncomputable def exactRepair (k:Nat)(w:E M P→K)(h:valid G k w):EdgeRepair (K:=K) G k where
  w:=w
  support:=changed G w
  budget:=h.2.2
  positive:=h.1
  consistent:=h.2.1
  unchanged e he:=by
    classical
    apply Classical.byContradiction
    intro hn
    exact he ((changed_mem G w e).2 hn)

theorem support_dominates {k:Nat}(R:EdgeRepair (K:=K) G k):
    (changed G R.w).length≤R.support.length := by
  apply List.Nodup.length_le_of_subset (changed_nodup G R.w)
  intro e he
  classical
  apply Classical.byContradiction
  intro h
  exact (changed_mem G R.w e).1 he (R.unchanged e h)

theorem edgeRepair_valid {k:Nat}(R:EdgeRepair (K:=K) G k):valid G k R.w :=
  ⟨R.positive,R.consistent,Nat.le_trans (support_dominates G R) R.budget⟩

theorem normalize_cut (F:List (Fin M))(hcut:multicut G F):
    ∃F':List (Fin M),F'.Nodup∧multicut G F'∧F'.length≤F.length := by
  classical
  let F':List (Fin M):=(List.finRange M).filter (fun a=>decide (a∈F))
  have hm:∀a:Fin M,a∈F'↔a∈F:=by intro a;simp [F']
  have hn:F'.Nodup:=List.Pairwise.filter _ (List.nodup_finRange _)
  refine ⟨F',hn,?_,List.Nodup.length_le_of_subset hn (fun a ha=>(hm a).mp ha)⟩
  intro i p
  exact hcut i (reach_mono G (fun a ha=>(hm a).mpr ha) p)

theorem literal_projection (k:Nat)(w:E M P→K)(h:valid G k w):
    ∃F:List (Fin M),F.Nodup∧multicut G F∧F.length≤(changed G w).length := by
  obtain ⟨F,hF,hc⟩:=direct_projection (exactRepair G k w h)
  obtain ⟨F',hn,hF',hlen⟩:=normalize_cut G F hF
  exact ⟨F',hn,hF',Nat.le_trans hlen hc⟩

theorem reduction_literal (k:Nat):
    (∃F:List (Fin M),F.Nodup∧multicut G F∧F.length≤k)↔
    (∃w:E M P→K,valid G k w) := by
  constructor
  · rintro ⟨F,_,hF,hlen⟩
    let R:EdgeRepair (K:=K) G k:=fromMetric (buildRepair G F k hF hlen)
    exact ⟨R.w,edgeRepair_valid G R⟩
  · rintro ⟨w,h⟩
    obtain ⟨F,hn,hF,hlen⟩:=literal_projection G k w h
    exact ⟨F,hn,hF,Nat.le_trans hlen h.2.2⟩

theorem reduction_literal_IOMR (k:Nat):
    (∃F:List (Fin M),F.Nodup∧multicut G F∧F.length≤k)↔
    (∃w:E M P→K,valid G k w∧∀e,(weight G e:K)≤w e) := by
  constructor
  · rintro ⟨F,_,hF,hlen⟩
    let R:Repair (K:=K) G k:=buildRepair G F k hF hlen
    exact ⟨(fromMetric R).w,edgeRepair_valid G (fromMetric R),fromMetric_inc R (build_inc G F k hF hlen)⟩
  · rintro ⟨w,h,_⟩
    exact (reduction_literal G k).mpr ⟨w,h⟩
end Field

#print axioms literal_projection
#print axioms reduction_literal
#print axioms reduction_literal_IOMR
end R200Literal
