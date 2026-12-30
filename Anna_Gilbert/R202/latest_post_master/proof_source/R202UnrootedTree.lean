import R202TreeGraphMetric
open Lean.Grind R202Tree R202Parent R202Climb R202TreeGraph
set_option linter.unusedSectionVars false
namespace R202Unrooted

inductive Walk {T:Type}(Adj:T→T→Prop):T→T→Type
 | nil (u:T):Walk Adj u u
 | cons {u v w:T}:Adj u v→Walk Adj v w→Walk Adj u w
namespace Walk
variable {T:Type}{Adj:T→T→Prop}{u v:T}
def support : {u v:T}→Walk Adj u v→List T
 | _,_,.nil u=>[u]
 | _,_,@Walk.cons _ _ u _ _ _ p=>u::support p
def len : {u v:T}→Walk Adj u v→Nat
 | _,_,.nil _=>0
 | _,_,.cons _ p=>len p+1
theorem support_length (p:Walk Adj u v):p.support.length=p.len+1 := by
  induction p with
  | nil=>rfl
  | cons h p ih=>simp [support,len,ih]
theorem begin_mem (p:Walk Adj u v):u∈p.support := by cases p <;> simp [support]
theorem end_mem (p:Walk Adj u v):v∈p.support := by
  induction p with
  |nil=>simp [support]
  |cons h p ih=>simp [support,ih]
theorem support_head (p:Walk Adj u v):p.support.head?=some u := by cases p <;> rfl
def second (p:Walk Adj u v):T :=
  match p with
  | .nil u=>u
  | @Walk.cons _ _ _ z _ _ _=>z
def Simple (p:Walk Adj u v):Prop:=p.support.Nodup
end Walk

/-- Ordinary tree graph described by existence and uniqueness of simple
paths. This is a standard equivalent tree definition, not a four-point
assumption. -/
structure UniquePathTree (T:Type) where
  Adj:T→T→Prop
  symm:∀u v,Adj u v→Adj v u
  loopless:∀u,¬Adj u u
  connected:∀u v,Nonempty {p:Walk Adj u v//p.Simple}
  unique:∀u v (p q:Walk Adj u v),p.Simple→q.Simple→p.support=q.support

noncomputable def chosen {T:Type}(G:UniquePathTree T)(u v:T):{p:Walk G.Adj u v//p.Simple} :=
  Classical.choice (G.connected u v)
noncomputable def gDepth {T:Type}(G:UniquePathTree T)(root v:T):Nat:=(chosen G v root).val.len
noncomputable def gParent {T:Type}(G:UniquePathTree T)(root v:T):T:=(chosen G v root).val.second

theorem depth_root {T:Type}(G:UniquePathTree T)(root:T):gDepth G root root=0 := by
  have h:=G.unique root root (chosen G root root).val (.nil _) (chosen G root root).property (by simp [Walk.Simple,Walk.support])
  have hlen:=congrArg List.length h
  rw [Walk.support_length] at hlen
  simp [Walk.support] at hlen
  unfold gDepth
  omega

theorem zero_depth_root {T:Type}(G:UniquePathTree T)(root v:T)(h:gDepth G root v=0):v=root := by
  unfold gDepth at h
  generalize he:(chosen G v root).val=p at h
  cases p with
  | nil=>rfl
  | cons h p=>simp [Walk.len] at h

/-- A chosen nonroot simple path begins with the actual parent edge, and
its tail is the unique chosen simple root path from the parent. -/
theorem parent_facts {T:Type}(G:UniquePathTree T)(root v:T)(hv:v≠root):
    G.Adj v (gParent G root v) ∧
      gDepth G root (gParent G root v)+1=gDepth G root v ∧
      (chosen G v root).val.support=v::(chosen G (gParent G root v) root).val.support := by
  let C:=chosen G v root
  have hsimple:C.val.Simple:=C.property
  unfold gParent gDepth
  change G.Adj v C.val.second ∧
    (chosen G C.val.second root).val.len+1=C.val.len ∧
      C.val.support=v::(chosen G C.val.second root).val.support
  generalize hp:C.val=p at *
  cases p with
  | nil=>contradiction
  | @cons _ z _ hadj tail =>
    change G.Adj v z ∧ (chosen G z root).val.len+1=tail.len+1 ∧
      v::tail.support=v::(chosen G z root).val.support
    have ht:tail.Simple := by
      unfold Walk.Simple at hsimple ⊢
      exact (List.nodup_cons.mp hsimple).2
    have he:=G.unique z root tail (chosen G z root).val ht (chosen G z root).property
    have hlen:=congrArg List.length he
    rw [Walk.support_length,Walk.support_length] at hlen
    exact ⟨hadj,by omega,by rw [he]⟩

noncomputable def toParent {T:Type}(G:UniquePathTree T)(root:T):ParentTree T :=
  ⟨root,gParent G root,gDepth G root,depth_root G root,zero_depth_root G root,
    fun v hv=>(parent_facts G root v hv).2.1⟩

/-- Actual graph root path equals the reverse of the constructed parent path. -/
theorem graph_root_path_eq {T:Type}(G:UniquePathTree T)(root v:T):
    (chosen G v root).val.support=(rootPath (toParent G root) v).reverse := by
  let P:=toParent G root
  let Q:=fun n=>∀v:T,P.depth v=n→(chosen G v root).val.support=(rootPath P v).reverse
  have hQ:∀n,Q n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hv
      by_cases h:v=root
      · subst v
        have he:=G.unique root root (chosen G root root).val (.nil _) (chosen G root root).property (by simp [Walk.Simple,Walk.support])
        have hd:P.depth root=0:=P.rootDepth
        rw [he]
        unfold rootPath
        rw [hd]
        rfl
      · have hf:=parent_facts G root v h
        have hpar:P.depth (P.parent v)+1=P.depth v:=P.parentDepth v h
        have hlt:P.depth (P.parent v)<n:=by omega
        have hi:=ih (P.depth (P.parent v)) hlt (P.parent v) rfl
        change (chosen G v root).val.support=(rootPath P v).reverse
        rw [rootPath_parent P v h,List.reverse_append]
        change (chosen G v root).val.support=v::(rootPath P (P.parent v)).reverse
        rw [←hi]
        exact hf.2.2
  exact hQ (P.depth v) v rfl

/-- Every ordinary graph edge of a unique-simple-path tree is precisely a
parent-child edge after rooting. -/
theorem graph_edge_parent {T:Type}(G:UniquePathTree T)(root u v:T)(h:G.Adj u v):
    (u≠root ∧ gParent G root u=v) ∨ (v≠root ∧ gParent G root v=u) := by
  have hne:u≠v:=by intro he;subst v;exact G.loopless u h
  let P:=toParent G root
  have hpU:=graph_root_path_eq G root u
  have hpV:=graph_root_path_eq G root v
  classical
  have hnot : u∉(chosen G v root).val.support ∨ v∉(chosen G u root).val.support := by
    by_cases hu:u∈(chosen G v root).val.support
    · right
      intro hv
      rw [hpV] at hu
      rw [hpU] at hv
      have huu:u∈rootPath P v:=by simpa using hu
      have hvv:v∈rootPath P u:=by simpa using hv
      have h1:=strict_ancestor_depth P u v huu hne
      have h2:=strict_ancestor_depth P v u hvv (fun h=>hne h.symm)
      omega
    · exact Or.inl hu
  have edgeFromNotMem (a b:T)(hab:G.Adj a b)(hnm:a∉(chosen G b root).val.support):
      a≠root ∧ gParent G root a=b := by
    have hnr:a≠root := by
      intro he
      subst a
      -- The endpoint belongs to every walk support.
      have hend := Walk.end_mem (chosen G b root).val
      exact hnm hend
    let p:Walk G.Adj a root:=.cons hab (chosen G b root).val
    have hs:p.Simple := by
      unfold Walk.Simple
      change (a::(chosen G b root).val.support).Nodup
      exact List.nodup_cons.mpr ⟨hnm,(chosen G b root).property⟩
    have he:=G.unique a root (chosen G a root).val p (chosen G a root).property hs
    have hf:=parent_facts G root a hnr
    rw [hf.2.2] at he
    change a::(chosen G (gParent G root a) root).val.support=a::(chosen G b root).val.support at he
    have htail: (chosen G (gParent G root a) root).val.support=(chosen G b root).val.support := List.cons.inj he |>.2
    have hh:=congrArg List.head? htail
    rw [Walk.support_head,Walk.support_head] at hh
    exact ⟨hnr,Option.some.inj hh⟩
  cases hnot with
  | inl h1 => exact Or.inl (edgeFromNotMem u v h h1)
  | inr h2 => exact Or.inr (edgeFromNotMem v u (G.symm u v h) h2)




#print axioms Walk.support_length
#print axioms Walk.begin_mem
#print axioms Walk.end_mem
#print axioms Walk.support_head
#print axioms depth_root
#print axioms zero_depth_root
#print axioms parent_facts
#print axioms graph_root_path_eq
#print axioms graph_edge_parent
end R202Unrooted
