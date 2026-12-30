import R202ClimbMetric
open Lean.Grind GilbertQ7Core R202Tree R202Parent R202Climb
set_option linter.unusedSectionVars false
namespace R202TreeGraph

inductive ParentWalk {T:Type}(P:ParentTree T):T→T→Type
 | nil (u:T):ParentWalk P u u
 | up {u v:T}:u≠P.root→ParentWalk P (P.parent u) v→ParentWalk P u v
 | down {c v:T}:c≠P.root→ParentWalk P c v→ParentWalk P (P.parent c) v

namespace ParentWalk
variable {T:Type}{P:ParentTree T}{u v w:T}
def append : {u v w:T} → ParentWalk P u v → ParentWalk P v w → ParentWalk P u w
  | _,_,_,.nil _,q => q
  | _,_,_,.up h p,q => .up h (append p q)
  | _,_,_,.down h p,q => .down h (append p q)
end ParentWalk

section Field
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast

def walkWeight {T:Type}{P:ParentTree T}(wt:T→K){u v:T}:ParentWalk P u v→K
 | .nil _=>0
 | @ParentWalk.up _ _ u _ _ p=>wt u+walkWeight wt p
 | @ParentWalk.down _ _ c _ _ p=>wt c+walkWeight wt p

theorem walkWeight_append {T:Type}{P:ParentTree T}(wt:T→K){u v w:T}
    (p:ParentWalk P u v)(q:ParentWalk P v w):
    walkWeight wt (p.append q)=walkWeight wt p+walkWeight wt q := by
  induction p with
  | nil => simp only [ParentWalk.append,walkWeight];grind
  | up h p ih=>simp only [ParentWalk.append,walkWeight,ih];grind
  | down h p ih=>simp only [ParentWalk.append,walkWeight,ih];grind

theorem cutSep_triangle (a b c:Bool):cutSep a c≤cutSep a b+cutSep b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem treeDist_triangle {T:Type}[DecidableEq T](R:RootPaths T)(L:List T)(wt:T→K)
    (hw:∀e∈L,0≤wt e)(u v w:T):
    treeDist R L wt u w≤treeDist R L wt u v+treeDist R L wt v w := by
  unfold treeDist
  rw [←sumList_add]
  apply sumList_mono
  intro e he
  have h:=cutSep_triangle (memberBit R e u) (memberBit R e v) (memberBit R e w)
  have hc:=natCast_le (K:=K) h
  have hm:=mul_le_left hc (hw e he)
  grind

theorem parent_edge_distance {T:Type}[DecidableEq T](P:ParentTree T)(L:List T)(wt:T→K)
    (hn:L.Nodup)(hcover:∀v:T,v∈L)(u:T)(hu:u≠P.root):
    treeDist (toRootPaths P) L wt u (P.parent u)=wt u := by
  have hd:=P.parentDepth u hu
  have hne:u≠P.parent u:=by intro h;rw [←h] at hd;omega
  rw [treeDist_climb_left P L wt hn hcover u (P.parent u) hne (by omega),treeDist_self]
  grind

/-- Every walk in the actual parent-edge weighted tree has cost at least
the root-path symmetric-difference distance. -/
theorem tree_walk_lower {T:Type}[DecidableEq T](P:ParentTree T)(L:List T)(wt:T→K)
    (hn:L.Nodup)(hcover:∀v:T,v∈L)(hw:∀e∈L,0≤wt e)
    {u v:T}(p:ParentWalk P u v):
    treeDist (toRootPaths P) L wt u v≤walkWeight wt p := by
  induction p with
  | nil u => rw [treeDist_self,walkWeight];grind
  | @up u v hu p ih =>
    have ht:=treeDist_triangle (toRootPaths P) L wt hw u (P.parent u) v
    rw [parent_edge_distance P L wt hn hcover u hu] at ht
    simp only [walkWeight]
    grind
  | @down c v hc p ih =>
    have ht:=treeDist_triangle (toRootPaths P) L wt hw (P.parent c) c v
    rw [treeDist_sym (toRootPaths P) L wt (P.parent c) c,parent_edge_distance P L wt hn hcover c hc] at ht
    simp only [walkWeight]
    grind

/-- Construct an actual parent-edge path achieving the symmetric-difference
distance, by climbing the deeper endpoint. -/
theorem tree_walk_attains {T:Type}[DecidableEq T](P:ParentTree T)(L:List T)(wt:T→K)
    (hn:L.Nodup)(hcover:∀v:T,v∈L)(u v:T):
    ∃p:ParentWalk P u v,walkWeight wt p=treeDist (toRootPaths P) L wt u v := by
  let Q:=fun n=>∀u v:T,P.depth u+P.depth v=n→
      ∃p:ParentWalk P u v,walkWeight wt p=treeDist (toRootPaths P) L wt u v
  have hQ:∀n,Q n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u v hsum
      by_cases h:u=v
      · subst v
        exact ⟨.nil _,by rw [walkWeight,treeDist_self]⟩
      · by_cases hd:P.depth v≤P.depth u
        · have hnr:=deeper_nonroot P u v h hd
          have hp:=P.parentDepth u hnr
          obtain ⟨p,hpweight⟩:=ih (P.depth (P.parent u)+P.depth v) (by omega) (P.parent u) v rfl
          refine ⟨.up hnr p,?_⟩
          rw [walkWeight,hpweight,treeDist_climb_left P L wt hn hcover u v h hd]
        · have hd':P.depth u≤P.depth v:=by omega
          have hnr:=deeper_nonroot P v u (fun he=>h he.symm) hd'
          have hp:=P.parentDepth v hnr
          obtain ⟨p,hpweight⟩:=ih (P.depth u+P.depth (P.parent v)) (by omega) u (P.parent v) rfl
          let q:ParentWalk P (P.parent v) v:=.down hnr (.nil _)
          refine ⟨p.append q,?_⟩
          rw [walkWeight_append,hpweight,treeDist_climb_right P L wt hn hcover u v h hd']
          dsimp [q,walkWeight]
          grind
  exact hQ (P.depth u+P.depth v) u v rfl

/-- Principal ordinary weighted shortest-path representation for a rooted
parent-edge tree: actual walk minimum exists and equals treeDist. -/
theorem parent_graph_shortest_metric {T:Type}[DecidableEq T](P:ParentTree T)(L:List T)(wt:T→K)
    (hn:L.Nodup)(hcover:∀v:T,v∈L)(hw:∀e∈L,0≤wt e)(u v:T):
    (∃p:ParentWalk P u v,walkWeight wt p=treeDist (toRootPaths P) L wt u v) ∧
      ∀p:ParentWalk P u v,treeDist (toRootPaths P) L wt u v≤walkWeight wt p :=
  ⟨tree_walk_attains P L wt hn hcover u v,fun p=>tree_walk_lower P L wt hn hcover hw p⟩

theorem parent_graph_metric_unique {T:Type}[DecidableEq T](P:ParentTree T)(L:List T)(wt:T→K)
    (hn:L.Nodup)(hcover:∀v:T,v∈L)(hw:∀e∈L,0≤wt e)(dist:T→T→K)
    (hd:∀u v,(∃p:ParentWalk P u v,walkWeight wt p=dist u v) ∧
      ∀p:ParentWalk P u v,dist u v≤walkWeight wt p):
    ∀u v,dist u v=treeDist (toRootPaths P) L wt u v := by
  intro u v
  obtain ⟨p,hp⟩:=(hd u v).1
  obtain ⟨q,hq⟩:=tree_walk_attains P L wt hn hcover u v
  have h1:=tree_walk_lower P L wt hn hcover hw p
  have h2:dist u v≤walkWeight wt q := (hd u v).2 q
  rw [hp] at h1
  rw [hq] at h2
  grind

/-- Actual full-support weighted fit counterexample for any shortest-path
metric on a finite rooted parent-edge graph, not merely an abstract cut
representation. -/
theorem weighted_tree_shortest_fit_obstruction (N:Nat)(hn:1≤N)
    (Tg:∀i j k:R202Ambient.Vertex N,R202Ambient.AmbientTriangle i j k)
    {T:Type}[DecidableEq T](P:ParentTree T)(L:List T)(wt:T→K)
    (hL:L.Nodup)(hcover:∀v:T,v∈L)(hw:∀e∈L,0≤wt e)(dist:T→T→K)
    (hd:∀u v,(∃p:ParentWalk P u v,walkWeight wt p=dist u v) ∧
      ∀p:ParentWalk P u v,dist u v≤walkWeight wt p)
    (embed:R202Ambient.Vertex N→T):
    let eps:K:=R202Weighted.epsilon N
    R202Measure.mixMean eps (fun x=>R202Measure.mixMean eps (fun y=>R202Measure.mixMean eps
      (fun z=>R202FullSupport.scaledSlim (K:=K) Tg x y z)))≤13 ∧
    (1-eps)*(1-eps)*R202Measure.nMark N≤R202Measure.mixMean eps (fun x=>R202Measure.mixMean eps
      (fun y=>R202FullSupport.scaledError (fun i j=>dist (embed i) (embed j)) x y)) := by
  have he:dist=treeDist (toRootPaths P) L wt := by
    funext u v
    exact parent_graph_metric_unique P L wt hL hcover hw dist hd u v
  rw [he]
  exact full_support_parent_tree_obstruction N hn Tg P L wt hw embed

#print axioms weighted_tree_shortest_fit_obstruction
end Field
#print axioms treeDist_triangle
#print axioms tree_walk_lower
#print axioms tree_walk_attains
#print axioms parent_graph_shortest_metric
end R202TreeGraph
