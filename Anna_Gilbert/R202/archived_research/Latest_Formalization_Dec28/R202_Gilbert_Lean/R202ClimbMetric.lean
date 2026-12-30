import R202ExplicitWeights
open Lean.Grind GilbertQ7Core R202Tree R202Parent
set_option linter.unusedSectionVars false
namespace R202Climb

theorem strict_ancestor_depth {T:Type}(P:ParentTree T)(a v:T)
    (ha:a∈rootPath P v)(hne:a≠v):P.depth a<P.depth v := by
  by_cases hv:v=P.root
  · have hd:P.depth v=0 := by rw [hv,P.rootDepth]
    unfold rootPath at ha
    rw [hd] at ha
    simp [fuelPath] at ha
    contradiction
  · rw [rootPath_parent P v hv] at ha
    rcases List.mem_append.mp ha with h|h
    · have hb:=rootPath_depth_bound P (P.parent v) a h
      have hp:=P.parentDepth v hv
      omega
    · simp at h
      contradiction

theorem deeper_not_ancestor {T:Type}(P:ParentTree T)(u v:T)
    (hne:u≠v)(hd:P.depth v≤P.depth u):u∉rootPath P v := by
  intro h
  have hs:=strict_ancestor_depth P u v h hne
  omega

theorem deeper_nonroot {T:Type}(P:ParentTree T)(u v:T)
    (hne:u≠v)(hd:P.depth v≤P.depth u):u≠P.root := by
  intro h
  have hu:P.depth u=0:=by rw [h,P.rootDepth]
  have hv:P.depth v=0:=by omega
  have hvroot:=P.zeroRoot v hv
  exact hne (h.trans hvroot.symm)

section Field
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast

theorem sum_delta_absent {T:Type}[DecidableEq T](L:List T)(u:T)(a:K)(h:u∉L):
    (L.map (fun e=>if e=u then a else 0)).sum=0 := by
  induction L with
  | nil=>simp
  | cons e L ih =>
    have he:e≠u := by intro he;subst e;exact h (by simp)
    have ht:u∉L:=fun hh=>h (by simp [hh])
    simp [he,ih ht];grind

theorem sum_delta_single {T:Type}[DecidableEq T](L:List T)(u:T)(a:K)
    (hn:L.Nodup)(hu:u∈L):(L.map (fun e=>if e=u then a else 0)).sum=a := by
  induction L with
  | nil=>simp at hu
  | cons e L ih =>
    have hp:=List.nodup_cons.mp hn
    simp only [List.mem_cons] at hu
    rcases hu with h|h
    · subst e
      have hzero:=sum_delta_absent L u a hp.1
      simp [hzero];grind
    · have he:e≠u:=fun he=>hp.1 (he.symm ▸ h)
      simp [he,ih hp.2 h];grind

theorem cutSep_sym (a b:Bool):cutSep a b=cutSep b a := by cases a <;> cases b <;> decide

theorem treeDist_sym {T:Type}[DecidableEq T](R:RootPaths T)(L:List T)(wt:T→K)(u v:T):
    treeDist R L wt u v=treeDist R L wt v u := by
  unfold treeDist
  have he:(fun e=>wt e*(cutSep (memberBit R e u) (memberBit R e v):K))=
      (fun e=>wt e*(cutSep (memberBit R e v) (memberBit R e u):K)) := by
    funext e;rw [cutSep_sym]
  rw [he]

theorem treeDist_self {T:Type}[DecidableEq T](R:RootPaths T)(L:List T)(wt:T→K)(u:T):
    treeDist R L wt u u=0 := by
  unfold treeDist
  have he:(fun e=>wt e*(cutSep (memberBit R e u) (memberBit R e u):K))=(fun _=>(0:K)) := by
    funext e;unfold cutSep;simp;grind
  rw [he,sumList_const]
  grind

/-- Exact climb recursion of the root-path weighted metric, with the actual
single edge to parent counted once. No assumption of four-point enters. -/
theorem treeDist_climb_left {T:Type}[DecidableEq T](P:ParentTree T)(L:List T)(wt:T→K)
    (hn:L.Nodup)(hcover:∀u:T,u∈L)(u v:T)
    (hne:u≠v)(hd:P.depth v≤P.depth u):
    treeDist (toRootPaths P) L wt u v=
      wt u+treeDist (toRootPaths P) L wt (P.parent u) v := by
  let R:=toRootPaths P
  have hnr:=deeper_nonroot P u v hne hd
  have huNot:=deeper_not_ancestor P u v hne hd
  have hdpar:=P.parentDepth u hnr
  have hupNot:u∉rootPath P (P.parent u) := by
    intro h
    have hh:=rootPath_depth_bound P (P.parent u) u h
    omega
  have he : (fun e=>wt e*(cutSep (memberBit R e u) (memberBit R e v):K))=
      (fun e=>wt e*(cutSep (memberBit R e (P.parent u)) (memberBit R e v):K)+(if e=u then wt u else 0)) := by
    funext e
    by_cases he:e=u
    · subst e
      have hb1:memberBit R u u=true := by unfold memberBit R toRootPaths;simp only;exact decide_eq_true (rootPath_self P u)
      have hb2:memberBit R u v=false := by unfold memberBit R toRootPaths;simp only;exact decide_eq_false huNot
      have hb3:memberBit R u (P.parent u)=false := by unfold memberBit R toRootPaths;simp only;exact decide_eq_false hupNot
      rw [hb1,hb2,hb3]
      simp [cutSep]
      grind
    · have hmem:e∈rootPath P u↔e∈rootPath P (P.parent u) := by
        rw [rootPath_parent P u hnr,List.mem_append]
        simp [he]
      have hb:memberBit R e u=memberBit R e (P.parent u) := by
        unfold memberBit R toRootPaths;simp only
        by_cases hm:e∈rootPath P u
        · have hp:=hmem.mp hm
          simp [hm,hp]
        · have hn:e∉rootPath P (P.parent u):=fun hp=>hm (hmem.mpr hp)
          simp [hm,hn]
      rw [hb]
      simp [he]
      grind
  unfold treeDist
  change (L.map (fun e=>wt e*(cutSep (memberBit R e u) (memberBit R e v):K))).sum=_
  rw [he,sumList_add,sum_delta_single L u (wt u) hn (hcover u)]
  grind

theorem treeDist_climb_right {T:Type}[DecidableEq T](P:ParentTree T)(L:List T)(wt:T→K)
    (hn:L.Nodup)(hcover:∀u:T,u∈L)(u v:T)
    (hne:u≠v)(hd:P.depth u≤P.depth v):
    treeDist (toRootPaths P) L wt u v=
      wt v+treeDist (toRootPaths P) L wt u (P.parent v) := by
  rw [treeDist_sym (toRootPaths P) L wt u v,
    treeDist_climb_left P L wt hn hcover v u (fun h=>hne h.symm) hd,
    treeDist_sym (toRootPaths P) L wt (P.parent v) u]

/-- Any distance obtained by the usual climb-to-common-ancestor recursion
on actual rooted parent tree has this root-path symmetric-difference value.
This identifies the metric without assuming a four-point property. -/
def ClimbRecurrence {T:Type}(P:ParentTree T)(wt:T→K)(d:T→T→K):Prop:=
  (∀u,d u u=0) ∧
  (∀u v,u≠v→P.depth v≤P.depth u→d u v=wt u+d (P.parent u) v) ∧
  (∀u v,u≠v→P.depth u≤P.depth v→d u v=wt v+d u (P.parent v))

theorem climb_metric_unique {T:Type}[DecidableEq T](P:ParentTree T)(L:List T)(wt:T→K)
    (hn:L.Nodup)(hcover:∀u:T,u∈L)(d:T→T→K)(hd:ClimbRecurrence P wt d):
    ∀u v,d u v=treeDist (toRootPaths P) L wt u v := by
  let Q:=fun n=>∀u v:T,P.depth u+P.depth v=n→d u v=treeDist (toRootPaths P) L wt u v
  have hQ:∀n,Q n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u v hsum
      by_cases he:u=v
      · subst v
        rw [hd.1,treeDist_self]
      · by_cases hdep:P.depth v≤P.depth u
        · have hnr:=deeper_nonroot P u v he hdep
          have hpar:=P.parentDepth u hnr
          have hsmall:P.depth (P.parent u)+P.depth v<n := by omega
          rw [hd.2.1 u v he hdep,treeDist_climb_left P L wt hn hcover u v he hdep,
            ih _ hsmall (P.parent u) v rfl]
        · have hdep':P.depth u≤P.depth v := by omega
          have hnr:=deeper_nonroot P v u (fun h=>he h.symm) hdep'
          have hpar:=P.parentDepth v hnr
          have hsmall:P.depth u+P.depth (P.parent v)<n := by omega
          rw [hd.2.2 u v he hdep',treeDist_climb_right P L wt hn hcover u v he hdep',
            ih _ hsmall u (P.parent v) rfl]
  intro u v
  exact hQ (P.depth u+P.depth v) u v rfl
end Field

#print axioms treeDist_climb_left
#print axioms treeDist_climb_right
#print axioms climb_metric_unique
end R202Climb
