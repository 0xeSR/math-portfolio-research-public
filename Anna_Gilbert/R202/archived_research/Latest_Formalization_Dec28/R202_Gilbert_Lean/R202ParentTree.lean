import R202TreeFourPoint
open Lean.Grind R202Tree R202FullSupport R202Ambient R202Measure R202Weighted GilbertQ7Core
set_option linter.unusedSectionVars false
namespace R202Parent
/-- Actual rooted finite tree data: each nonroot parent reduces depth by one.
The path representation and compatible-cut property are proved below. -/
structure ParentTree (T:Type) where
  root:T
  parent:T→T
  depth:T→Nat
  rootDepth:depth root=0
  zeroRoot:∀v,depth v=0→v=root
  parentDepth:∀v,v≠root→depth (parent v)+1=depth v

def fuelPath {T:Type}(P:ParentTree T):(n:Nat)→T→List T
 | 0,v => [v]
 | n+1,v => fuelPath P n (P.parent v)++[v]

def rootPath {T:Type}(P:ParentTree T)(v:T):List T:=fuelPath P (P.depth v) v

theorem rootPath_self {T:Type}(P:ParentTree T)(v:T):v∈rootPath P v := by
  unfold rootPath
  cases P.depth v <;> simp [fuelPath]

theorem rootPath_parent {T:Type}(P:ParentTree T)(v:T)(hv:v≠P.root):
    rootPath P v=rootPath P (P.parent v)++[v] := by
  unfold rootPath
  rw [←P.parentDepth v hv]
  rfl

theorem rootPath_depth_bound {T:Type}(P:ParentTree T)(v:T):
    ∀a∈rootPath P v,P.depth a≤P.depth v := by
  let Q:=fun n=>∀v:T,P.depth v=n→∀a∈rootPath P v,P.depth a≤n
  have hQ:∀n,Q n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hv a ha
      by_cases h0:n=0
      · have hv0:P.depth v=0 := hv.trans h0
        unfold rootPath at ha
        rw [hv0] at ha
        simp [fuelPath] at ha
        subst a
        omega
      · have hvr:v≠P.root := by intro he;rw [he,P.rootDepth] at hv;omega
        have hp:=P.parentDepth v hvr
        have hlt:P.depth (P.parent v)<n := by omega
        rw [rootPath_parent P v hvr] at ha
        rcases List.mem_append.mp ha with ha|ha
        · have h:=ih (P.depth (P.parent v)) hlt (P.parent v) rfl a ha
          omega
        · simp at ha
          subst a
          omega
  exact hQ (P.depth v) v rfl

theorem rootPath_nodup {T:Type}(P:ParentTree T)(v:T):
    (rootPath P v).Nodup := by
  let Q:=fun n=>∀v:T,P.depth v=n→(rootPath P v).Nodup
  have hQ:∀n,Q n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hv
      by_cases h0:n=0
      · have hv0:P.depth v=0 := hv.trans h0
        unfold rootPath
        rw [hv0]
        simp [fuelPath]
      · have hvr:v≠P.root := by intro he;rw [he,P.rootDepth] at hv;omega
        have hp:=P.parentDepth v hvr
        have hlt:P.depth (P.parent v)<n := by omega
        rw [rootPath_parent P v hvr,List.nodup_append]
        refine ⟨ih (P.depth (P.parent v)) hlt (P.parent v) rfl,by simp,?_⟩
        intro a ha b hb he
        simp at hb
        subst b
        subst a
        have h:=rootPath_depth_bound P (P.parent v) v ha
        omega
  exact hQ (P.depth v) v rfl

theorem rootPath_ancestor_prefix {T:Type}(P:ParentTree T)(a v:T)(ha:a∈rootPath P v):
    Prefix (rootPath P a) (rootPath P v) := by
  let Q:=fun n=>∀v:T,P.depth v=n→∀a∈rootPath P v,Prefix (rootPath P a) (rootPath P v)
  have hQ:∀n,Q n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hv a ha
      by_cases h0:n=0
      · have hv0:P.depth v=0 := hv.trans h0
        have he:rootPath P v=[v] := by unfold rootPath;rw [hv0];rfl
        rw [he] at ha
        simp at ha
        subst a
        exact ⟨[],by simp⟩
      · have hvr:v≠P.root := by intro he;rw [he,P.rootDepth] at hv;omega
        have hp:=P.parentDepth v hvr
        have hlt:P.depth (P.parent v)<n := by omega
        have hpar:Prefix (rootPath P (P.parent v)) (rootPath P v):=⟨[v],(rootPath_parent P v hvr).symm⟩
        rw [rootPath_parent P v hvr] at ha
        rcases List.mem_append.mp ha with ha|ha
        · exact prefix_trans (ih (P.depth (P.parent v)) hlt (P.parent v) rfl a ha) hpar
        · simp at ha
          subst a
          exact ⟨[],by simp⟩
  exact hQ (P.depth v) v rfl a ha

def toRootPaths {T:Type}(P:ParentTree T):RootPaths T :=
  ⟨rootPath P,rootPath_self P,rootPath_ancestor_prefix P⟩

section Field
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
theorem parent_tree_four_point {T:Type}[DecidableEq T](P:ParentTree T)(vertices:List T)(weight:T→K)
    (hw:∀e∈vertices,0≤weight e)(x y z w:T):
    let d:=treeDist (toRootPaths P) vertices weight
    d x z+d y w≤d x y+d z w ∨ d x z+d y w≤d x w+d y z :=
  rooted_tree_four_point (toRootPaths P) vertices weight hw x y z w

/-- Principal full-support obstruction for actual finite parent-tree data,
with no four-point assumption on the fitting tree. -/
theorem full_support_parent_tree_obstruction (N:Nat)(hn:1≤N)
    (Tg:∀i j k:Vertex N,AmbientTriangle i j k)
    {T:Type}[DecidableEq T](P:ParentTree T)(vertices:List T)(weight:T→K)
    (hw:∀e∈vertices,0≤weight e)(embed:Vertex N→T):
    let eps:K:=epsilon N
    mixMean eps (fun x=>mixMean eps (fun y=>mixMean eps (fun z=>scaledSlim (K:=K) Tg x y z)))≤13 ∧
    (1-eps)*(1-eps)*nMark N≤mixMean eps (fun x=>mixMean eps (fun y=>
      scaledError (fun i j=>treeDist (toRootPaths P) vertices weight (embed i) (embed j)) x y)) :=
  full_support_rooted_tree_obstruction N hn Tg (toRootPaths P) vertices weight hw embed
end Field

#print axioms rootPath_nodup
#print axioms rootPath_ancestor_prefix
#print axioms parent_tree_four_point
#print axioms full_support_parent_tree_obstruction
end R202Parent
