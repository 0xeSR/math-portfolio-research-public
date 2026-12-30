import GilbertDemand
open Lean.Grind GilbertDemand
set_option linter.unusedSectionVars false
namespace R200Edges
section Field
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast
variable {N M P:Nat}(G:DAG N M P)

def walkCost (w:E M P→K)(L:List (E M P)):K := (L.map w).sum

theorem walkCost_append (w:E M P→K)(L R:List (E M P)):
    walkCost w (L++R)=walkCost w L+walkCost w R := by
  induction L with
  | nil=>simp [walkCost];grind
  | cons e L ih=>
    change w e+walkCost w (L++R)=(w e+walkCost w L)+walkCost w R
    rw [ih];grind

theorem walkCost_unchanged (w:E M P→K)(L:List (E M P))
    (h:∀e∈L,w e=(weight G e:K)):
    walkCost w L=(costNat G L:K) := by
  induction L with
  | nil=>simp [walkCost,costNat];grind
  | cons e L ih=>
    have he:=h e (by simp)
    have ht:=ih (fun f hf=>h f (by simp [hf]))
    unfold walkCost at ht
    simp only [walkCost,List.map_cons,List.sum_cons,costNat,List.foldr_cons,GilbertSix.cast_add_nat]
    change w e+(List.map w L).sum=(weight G e:K)+(costNat G L:K)
    rw [he,ht]

/-- Literal edge repair: no ambient metric or completion assumption, only
positivity and consistency against every graph walk. -/
structure EdgeRepair (k:Nat) where
  w:E M P→K
  support:List (E M P)
  budget:support.length≤k
  positive:∀e,0<w e
  consistent:∀e L,Walk G (ends G e).1 (ends G e).2 L→w e≤walkCost w L
  unchanged:∀e,e∉support→w e=(weight G e:K)

def IncreaseOnly {k:Nat}(R:EdgeRepair (K:=K) G k):Prop:=∀e,(weight G e:K)≤R.w e

variable {G}

theorem direct_project_small {k:Nat}(R:EdgeRepair (K:=K) G k)(hs:R.support.length≤M):
    multicut G (basePart R.support) := by
  intro i p
  obtain ⟨j,hh,hl⟩:=untouched R.support hs i
  obtain ⟨L,hwalk,hcost,hbase⟩:=walk_of_reach G p
  have hlight:Walk G (.base (G.t i)) (.priv i j) [E.light i j]:=
    .edge (.light i j) (Or.inl rfl)
  have hw:Walk G (ends G (.heavy i j)).1 (ends G (.heavy i j)).2 (L++[E.light i j]):=
    .cat hwalk hlight
  have hp:=R.consistent (.heavy i j) _ hw
  rw [walkCost_append] at hp
  have hL:=walkCost_unchanged (K:=K) G R.w L (by
    intro e he
    obtain ⟨a,ha,hnot⟩:=hbase e he
    subst e
    exact R.unchanged _ (fun h=>hnot ((basePart_mem R.support a).mpr h)))
  rw [hL,hcost] at hp
  have hsingle:walkCost R.w [E.light i j]=R.w (.light i j):=by simp [walkCost];grind
  rw [hsingle,R.unchanged _ hl,R.unchanged _ hh,weight_light,weight_heavy] at hp
  have hi:=G.demand_forward i
  have hj:=(G.t i).isLt
  have he:N-(G.s i).val+1=((G.t i).val-(G.s i).val)+(N-(G.t i).val)+1:=by omega
  rw [he,GilbertSix.cast_add_nat,GilbertSix.cast_add_nat,Semiring.natCast_one] at hp
  grind

theorem direct_projection {k:Nat}(R:EdgeRepair (K:=K) G k):
    ∃F:List (Fin M),multicut G F∧F.length≤R.support.length := by
  by_cases hs:R.support.length≤M
  · exact ⟨basePart R.support,direct_project_small R hs,basePart_len R.support⟩
  · exact ⟨List.ofFn fun a:Fin M=>a,all_arcs_cut G,by simp;omega⟩

theorem metric_walk_bound {k:Nat}(R:Repair (K:=K) G k)
    {u v:V N M P}{L:List (E M P)}(p:Walk G u v L):
    R.d u v≤walkCost (fun e=>R.d (ends G e).1 (ends G e).2) L := by
  induction p with
  | nil u=>rw [R.zero];simp [walkCost]
  | @edge u v e he=>
    simp [walkCost]
    rcases he with he|he
    · rw [he];grind
    · rw [he,R.symm];grind
  | @cat u v w L Q p q hp hq=>
    rw [walkCost_append]
    have ht:=R.triangle u v w
    grind

def fromMetric {k:Nat}(R:Repair (K:=K) G k):EdgeRepair (K:=K) G k where
  w e:=R.d (ends G e).1 (ends G e).2
  support:=R.support
  budget:=R.budget
  positive e:=R.pos _ _ (ends_ne G e)
  consistent _e _L p:=metric_walk_bound R p
  unchanged:=R.unchanged

theorem fromMetric_inc {k:Nat}(R:Repair (K:=K) G k)(h:GilbertDemand.IncreaseOnly (K:=K) G R):
    R200Edges.IncreaseOnly G (fromMetric R) := h

theorem edge_reduction (G:DAG N M P)(k:Nat):
    (∃F:List (Fin M),multicut G F∧F.length≤k)↔Nonempty (EdgeRepair (K:=K) G k) := by
  constructor
  · rintro ⟨F,hF,hlen⟩
    exact ⟨fromMetric (buildRepair G F k hF hlen)⟩
  · rintro ⟨R⟩
    obtain ⟨F,hF,hlen⟩:=direct_projection R
    exact ⟨F,hF,Nat.le_trans hlen R.budget⟩

theorem edge_reduction_IOMR (G:DAG N M P)(k:Nat):
    (∃F:List (Fin M),multicut G F∧F.length≤k)↔
      ∃R:EdgeRepair (K:=K) G k,R200Edges.IncreaseOnly G R := by
  constructor
  · rintro ⟨F,hF,hlen⟩
    exact ⟨fromMetric (buildRepair G F k hF hlen),fromMetric_inc _ (build_inc G F k hF hlen)⟩
  · rintro ⟨R,_⟩
    exact (edge_reduction G k).mpr ⟨R⟩

end Field
#print axioms direct_projection
#print axioms edge_reduction
#print axioms edge_reduction_IOMR
end R200Edges
