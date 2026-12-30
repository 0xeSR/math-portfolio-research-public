import R202UnrootedTree
open Lean.Grind R202Tree R202Parent R202Climb R202TreeGraph R202Unrooted
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R202GraphTransfer
variable {T:Type}
theorem edge_iff (G:UniquePathTree T)(root u v:T):
 G.Adj u v ↔ (u≠root ∧ gParent G root u=v) ∨ (v≠root ∧ gParent G root v=u) :=by
 constructor
 · exact graph_edge_parent G root u v
 · intro h
   rcases h with ⟨hu,hp⟩|⟨hv,hp⟩
   · rw[←hp]
     exact (parent_facts G root u hu).1
   · rw[←hp]
     exact G.symm v _ (parent_facts G root v hv).1
noncomputable def toGraphWalk (G:UniquePathTree T)(root:T):{u v:T}→
 ParentWalk (toParent G root) u v→R202Unrooted.Walk G.Adj u v
 |_,_,.nil u=>.nil u
 |_,_,@ParentWalk.up _ _ u _ h p=>.cons ((parent_facts G root u h).1) (toGraphWalk G root p)
 |_,_,@ParentWalk.down _ _ childVertex _ h p=>.cons (G.symm childVertex _ ((parent_facts G root childVertex h).1)) (toGraphWalk G root p)
section Field
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
def originalWeight {G:UniquePathTree T}(w:T→T→K):{u v:T}→R202Unrooted.Walk G.Adj u v→K
 |_,_,.nil _=>0
 |_,_,@R202Unrooted.Walk.cons _ _ u v _ _ p=>w u v+originalWeight w p
noncomputable def parentWeight (G:UniquePathTree T)(root:T)(w:T→T→K)(v:T):K:=
 by
 classical
 exact if _ : v=root then 0 else w v (gParent G root v)
theorem parentWeight_of_ne (G:UniquePathTree T)(root:T)(w:T→T→K)(v:T)(h:v≠root):
 parentWeight G root w v=w v (gParent G root v):=by
 unfold parentWeight
 exact dif_neg h
theorem originalWeight_toGraphWalk (G:UniquePathTree T)(root:T)(w:T→T→K)
 (hSym:∀u v,G.Adj u v→w u v=w v u){u v:T}(p:ParentWalk (toParent G root) u v):
 originalWeight w (toGraphWalk G root p)=walkWeight (parentWeight G root w) p:=by
 induction p with
 |nil=>rfl
 |@up u v h p ih=>
   simp only[toGraphWalk,originalWeight,walkWeight,parentWeight_of_ne G root w u h]
   exact congrArg (fun a=>w u (gParent G root u)+a) ih
 |@down c v h p ih=>
   simp only[toGraphWalk,originalWeight,walkWeight,ih,parentWeight_of_ne G root w c h]
   rw[hSym c (gParent G root c) (parent_facts G root c h).1]
   rfl
theorem graphWalk_has_parent (G:UniquePathTree T)(root:T)(w:T→T→K)
 (hSym:∀u v,G.Adj u v→w u v=w v u){u v:T}(p:Walk G.Adj u v):
 ∃q:ParentWalk (toParent G root) u v,walkWeight (parentWeight G root w) q=originalWeight w p:=by
 induction p with
 |nil u=>exact ⟨.nil u,rfl⟩
 |@cons u x v h p ih=>
   obtain ⟨q,hq⟩:=ih
   rcases graph_edge_parent G root u x h with ⟨hu,hp⟩|⟨hx,hp⟩
   · have hpp:(toParent G root).parent u=x:=hp
     subst x
     exact ⟨.up hu q,by simp only[walkWeight,originalWeight,parentWeight_of_ne G root w u hu]; exact congrArg (fun a=>w u (gParent G root u)+a) hq⟩
   · have hpp:(toParent G root).parent x=u:=hp
     subst u
     refine ⟨.down hx q,?_⟩
     simp only[walkWeight,originalWeight,parentWeight_of_ne G root w x hx,hq]
     rw[hSym x (gParent G root x) (parent_facts G root x hx).1]
theorem parentWeight_nonnegative (G:UniquePathTree T)(root:T)(w:T→T→K)
 (hNon:∀u v,G.Adj u v→0≤w u v)(v:T):0≤parentWeight G root w v:=by
 classical
 by_cases h:v=root
 · simp[parentWeight,h]
 · rw[parentWeight_of_ne G root w v h]
   exact hNon _ _ (parent_facts G root v h).1
theorem unrooted_shortest_eq_parent (G:UniquePathTree T)(root:T)(w:T→T→K)
 (hSym:∀u v,G.Adj u v→w u v=w v u)
 (dist:T→T→K)(hd:∀u v,(∃p:Walk G.Adj u v,originalWeight w p=dist u v)∧∀p:Walk G.Adj u v,dist u v≤originalWeight w p):
 ∀u v,(∃q:ParentWalk (toParent G root) u v,walkWeight (parentWeight G root w) q=dist u v)∧
 ∀q:ParentWalk (toParent G root) u v,dist u v≤walkWeight (parentWeight G root w) q:=by
 intro u v
 obtain ⟨p,hp⟩:=(hd u v).1
 obtain ⟨q,hq⟩:=graphWalk_has_parent G root w hSym p
 refine ⟨⟨q,hq.trans hp⟩,?_⟩
 intro q
 rw[←originalWeight_toGraphWalk G root w hSym q]
 exact (hd u v).2 (toGraphWalk G root q)
theorem weighted_unrooted_tree_fit_obstruction (N:Nat)(hn:1≤N)
 (Tg:∀i j k:R202Ambient.Vertex N,R202Ambient.AmbientTriangle i j k)
 [DecidableEq T](G:UniquePathTree T)(root:T)(L:List T)(w:T→T→K)
 (hL:L.Nodup)(hcover:∀v:T,v∈L)(hNon:∀u v,G.Adj u v→0≤w u v)
 (hSym:∀u v,G.Adj u v→w u v=w v u)
 (dist:T→T→K)(hd:∀u v,(∃p:Walk G.Adj u v,originalWeight w p=dist u v)∧∀p:Walk G.Adj u v,dist u v≤originalWeight w p)
 (embed:R202Ambient.Vertex N→T):
 let eps:K:=R202Weighted.epsilon N
 R202Measure.mixMean eps (fun x=>R202Measure.mixMean eps (fun y=>R202Measure.mixMean eps
  (fun z=>R202FullSupport.scaledSlim (K:=K) Tg x y z)))≤13 ∧
 (1-eps)*(1-eps)*R202Measure.nMark N≤R202Measure.mixMean eps (fun x=>R202Measure.mixMean eps
  (fun y=>R202FullSupport.scaledError (fun i j=>dist (embed i) (embed j)) x y)) :=by
 exact weighted_tree_shortest_fit_obstruction N hn Tg (toParent G root) L (parentWeight G root w)
  hL hcover (fun e _=>parentWeight_nonnegative G root w hNon e) dist
  (unrooted_shortest_eq_parent G root w hSym dist hd) embed
noncomputable def unrootedDist [DecidableEq T](G:UniquePathTree T)(root:T)(L:List T)(w:T→T→K)(u v:T):K:=
 treeDist (toRootPaths (toParent G root)) L (parentWeight G root w) u v
theorem unrooted_dist_actual [DecidableEq T](G:UniquePathTree T)(root:T)(L:List T)(w:T→T→K)
 (hL:L.Nodup)(hcover:∀v:T,v∈L)(hNon:∀u v,G.Adj u v→0≤w u v)
 (hSym:∀u v,G.Adj u v→w u v=w v u)(u v:T):
 (∃p:Walk G.Adj u v,originalWeight w p=unrootedDist G root L w u v)∧
 ∀p:Walk G.Adj u v,unrootedDist G root L w u v≤originalWeight w p:=by
 obtain ⟨hExist,hMin⟩:=parent_graph_shortest_metric (toParent G root) L (parentWeight G root w) hL hcover
  (fun e _=>parentWeight_nonnegative G root w hNon e) u v
 obtain ⟨p,hp⟩:=hExist
 refine ⟨⟨toGraphWalk G root p,(originalWeight_toGraphWalk G root w hSym p).trans hp⟩,?_⟩
 intro q
 obtain ⟨z,hz⟩:=graphWalk_has_parent G root w hSym q
 rw[←hz]
 exact hMin z
noncomputable def ambientTriangles (N:Nat)(i j k:R202Ambient.Vertex N):R202Ambient.AmbientTriangle i j k:=
 Classical.choice (R202Ambient.ambientTriangle_exists i j k)
theorem actual_unrooted_tree_fit (N:Nat)(hn:1≤N)
 [DecidableEq T](G:UniquePathTree T)(root:T)(L:List T)(w:T→T→K)
 (hL:L.Nodup)(hcover:∀v:T,v∈L)(hNon:∀u v,G.Adj u v→0≤w u v)
 (hSym:∀u v,G.Adj u v→w u v=w v u)
 (embed:R202Ambient.Vertex N→T):
 let eps:K:=R202Weighted.epsilon N
 R202Measure.mixMean eps (fun x=>R202Measure.mixMean eps (fun y=>R202Measure.mixMean eps
  (fun z=>R202FullSupport.scaledSlim (K:=K) (ambientTriangles N) x y z)))≤13 ∧
 (1-eps)*(1-eps)*R202Measure.nMark N≤R202Measure.mixMean eps (fun x=>R202Measure.mixMean eps
  (fun y=>R202FullSupport.scaledError (fun i j=>unrootedDist G root L w (embed i) (embed j)) x y)) :=by
 exact weighted_unrooted_tree_fit_obstruction N hn (ambientTriangles N) G root L w hL hcover hNon hSym
  (unrootedDist G root L w) (unrooted_dist_actual G root L w hL hcover hNon hSym) embed
end Field
#print axioms edge_iff
#print axioms parentWeight_of_ne
#print axioms originalWeight_toGraphWalk
#print axioms graphWalk_has_parent
#print axioms parentWeight_nonnegative
#print axioms unrooted_shortest_eq_parent
#print axioms weighted_unrooted_tree_fit_obstruction
#print axioms unrooted_dist_actual
#print axioms actual_unrooted_tree_fit
end R202GraphTransfer
