import GilbertTraceGraph
import GilbertTreeCompiler
namespace GilbertTreeToPlan
open Lean.Grind GilbertQ3 GilbertWidthCompletion GilbertMetricGlue GilbertPlanMetric GilbertDPBacktrack GilbertTraceGraph GilbertTreeCompiler
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
variable {V:Type} [DecidableEq V]
def toPlan (adj:V→V→Bool)(w:V→V→Nat){u v:V}:Tree V u v→Plan
 |.tip a b=>if adj a b then .leaf (w a b) else .leaf 0
 |.par l r=>.par (toPlan adj w l) (toPlan adj w r)
 |.ser l r=>.ser (toPlan adj w l) (toPlan adj w r)
def toEdges (adj:V→V→Bool){u v:V}:Tree V u v→EList V
 |.tip a b=>if adj a b then [(a,b)] else []
 |.par l r=>toEdges adj l++toEdges adj r
 |.ser l r=>toEdges adj l++toEdges adj r
omit [DecidableEq V] in
theorem compile_tree_correct {u v:V}(t:Tree V u v)(h:treeOK t)(adj:V→V→Bool)
 (w:V→V→Nat)(D:V→V→Prop)(hAdj:∀x y,adj x y=true↔D x y)
 (hSym:∀x y,D x y→D y x)(hPos:∀x y,D x y→0<w x y):
 let p:=toPlan adj w t
 let E:=toEdges adj t
 planLeaves p=treeN t∧Listing (treeE t) D E∧
 (∀io c (x:K),Feasible io p c x↔MetricFeasible io w (treeV t) E u v c x)∧TraceRealizes (K:=K) w (treeV t) E u v p:=by
 induction t with
 |tip u v=>
   have ne:u≠v:=h
   by_cases hD:D u v
   · have hA:adj u v=true:=(hAdj u v).mpr hD
     simp only[toPlan,toEdges,hA,if_true,planLeaves,treeN,treeE,treeV]
     refine ⟨trivial,?_,⟨fun io c t=>leaf_real_iff io w u v ne (hPos u v hD) c t,trace_leaf_real w u v ne (hPos u v hD)⟩⟩
     refine ⟨?_,by simp⟩
     intro x y
     constructor
     · intro h;exact ⟨(u,v),by simp,h.2⟩
     · intro h
       obtain ⟨e,he,h⟩:=h
       have he':e=(u,v):=by simpa using he
       subst e
       refine ⟨?_,h⟩
       rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
       · exact hD
       · exact hSym _ _ hD
   · have hA:adj u v=false:=by cases he:adj u v;exact rfl;exact False.elim (hD ((hAdj u v).mp he))
     simp only[toPlan,toEdges,hA,Bool.false_eq_true,if_false,planLeaves,treeN,treeE,treeV]
     refine ⟨trivial,?_,⟨fun io c t=>leaf_blank_iff io w u v ne c t,trace_leaf_blank w u v ne⟩⟩
     refine ⟨?_,by simp⟩
     intro x y
     constructor
     · intro h
       rcases h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
       · exact False.elim (hD h.1)
       · exact False.elim (hD (hSym _ _ h.1))
     · intro h;obtain ⟨e,he,_⟩:=h;contradiction
 | @par u v l r il ir=>
   let p:=toPlan adj w l
   let q:=toPlan adj w r
   let E:=toEdges adj l
   let F:=toEdges adj r
   obtain ⟨hp,hE,ep,tp⟩:=il h.1
   obtain ⟨hq,hF,eq,tq⟩:=ir h.2.1
   have hL:=ends (ok_net l h.1)
   have hR:=ends (ok_net r h.2.1)
   have hMeet:∀x,OnOverlap (treeV l) (treeV r) x→x=u∨x=v:=fun x hx=>h.2.2.1 x hx.1 hx.2
   have hEL:=listing_endpoints (ok_net l h.1) E hE
   have hER:=listing_endpoints (ok_net r h.2.1) F hF
   change planLeaves (.par p q)=treeN l+treeN r∧Listing (EUnion (treeE l) (treeE r)) D (E++F)∧
       (∀io c (x:K),Feasible io (.par p q) c x↔MetricFeasible io w (GilbertWidthCompletion.Union (treeV l) (treeV r)) (E++F) u v c x)∧TraceRealizes (K:=K) w (GilbertWidthCompletion.Union (treeV l) (treeV r)) (E++F) u v (.par p q)
   refine ⟨by change planLeaves p+planLeaves q=treeN l+treeN r;rw[hp,hq],listing_merge _ _ D E F hE hF h.2.2.2,?_,?_⟩
   · intro io c x
     rw[metric_parallel_iff io w _ _ E F u v ⟨hL.1,hR.1⟩ ⟨hL.2.1,hR.2.1⟩ hMeet hEL hER]
     change (∃i≤c,Feasible io p i x∧Feasible io q (c-i) x)↔_
     constructor
     · intro h;obtain ⟨i,hi,h1,h2⟩:=h;exact ⟨i,hi,(ep io i x).mp h1,(eq io (c-i) x).mp h2⟩
     · intro h;obtain ⟨i,hi,h1,h2⟩:=h;exact ⟨i,hi,(ep io i x).mpr h1,(eq io (c-i) x).mpr h2⟩
   · exact trace_parallel w _ _ E F u v p q ⟨hL.1,hR.1⟩ ⟨hL.2.1,hR.2.1⟩ hMeet hEL hER tp tq
 | @ser u x v l r il ir=>
   let p:=toPlan adj w l
   let q:=toPlan adj w r
   let E:=toEdges adj l
   let F:=toEdges adj r
   obtain ⟨hp,hE,ep,tp⟩:=il h.1
   obtain ⟨hq,hF,eq,tq⟩:=ir h.2.1
   have hL:=ends (ok_net l h.1)
   have hR:=ends (ok_net r h.2.1)
   have hMeet:∀k,OnOverlap (treeV l) (treeV r) k→k=x:=fun k hk=>h.2.2.1 k hk.1 hk.2
   have hEL:=listing_endpoints (ok_net l h.1) E hE
   have hER:=listing_endpoints (ok_net r h.2.1) F hF
   change planLeaves (.ser p q)=treeN l+treeN r∧Listing (EUnion (treeE l) (treeE r)) D (E++F)∧
       (∀io c (t:K),Feasible io (.ser p q) c t↔MetricFeasible io w (GilbertWidthCompletion.Union (treeV l) (treeV r)) (E++F) u v c t)∧TraceRealizes (K:=K) w (GilbertWidthCompletion.Union (treeV l) (treeV r)) (E++F) u v (.ser p q)
   refine ⟨by change planLeaves p+planLeaves q=treeN l+treeN r;rw[hp,hq],listing_merge _ _ D E F hE hF h.2.2.2.2,?_,?_⟩
   · intro io c t
     rw[metric_series_iff io w _ _ E F u x v hL.1 hL.2.1 hR.1 hR.2.1 hL.2.2 hR.2.2 h.2.2.2.1 hMeet hEL hER]
     change (∃i≤c,∃a b,Feasible io p i a∧Feasible io q (c-i) b∧Tri a b t)↔_
     constructor
     · intro h;obtain ⟨i,hi,a,b,h1,h2,hT⟩:=h;exact ⟨i,hi,a,b,(ep io i a).mp h1,(eq io (c-i) b).mp h2,hT⟩
     · intro h;obtain ⟨i,hi,a,b,h1,h2,hT⟩:=h;exact ⟨i,hi,a,b,(ep io i a).mpr h1,(eq io (c-i) b).mpr h2,hT⟩
   · exact trace_series w _ _ E F u x v p q hL.1 hL.2.1 hR.1 hR.2.1 hL.2.2 hR.2.2 h.2.2.2.1 hMeet hEL hER tp tq
end GilbertTreeToPlan
#print axioms GilbertTreeToPlan.compile_tree_correct
