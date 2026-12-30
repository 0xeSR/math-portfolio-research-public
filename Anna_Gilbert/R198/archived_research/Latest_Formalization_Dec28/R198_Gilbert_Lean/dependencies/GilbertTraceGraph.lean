import GilbertDPBacktrack
namespace GilbertTraceGraph
open Lean.Grind GilbertQ3 GilbertWidthCompletion GilbertMetricGlue GilbertPlanMetric GilbertBagElimination GilbertWalkMetric GilbertWidthGraphRepair GilbertIntegerRepair GilbertOptimalRepair GilbertDPBacktrack
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
variable {V:Type}
def outputValues : Plan→Trace→List Nat
 |.leaf w,.leaf x=>if w=0 then [] else [x]
 |.par p q,.par _ l r=>outputValues p l++outputValues q r
 |.ser p q,.ser _ _ _ l r=>outputValues p l++outputValues q r
 |_,_=>[]
def ReadValues (d:V→V→K):EList V→List Nat→Prop
 |[],[]=>True
 |e::E,n::ns=>d e.1 e.2=(n:K)∧ReadValues d E ns
 |_,_=>False
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem read_values_length (d:V→V→K)(E:EList V)(ns:List Nat)(h:ReadValues d E ns):E.length=ns.length:=by
 induction E generalizing ns with
 |nil=>cases ns <;> simp_all[ReadValues]
 |cons e E ih=>
   cases ns with
   |nil=>exact False.elim h
   |cons n ns=>simp only[List.length_cons];exact congrArg (fun x=>x+1) (ih ns h.2)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem read_values_append (d:V→V→K)(E F:EList V)(ns ms:List Nat)(h:ReadValues d E ns)(h':ReadValues d F ms):ReadValues d (E++F) (ns++ms):=by
 induction E generalizing ns with
 |nil=>cases ns with |nil=>exact h' |cons n ns=>exact False.elim h
 |cons e E ih=>
   cases ns with
   |nil=>exact False.elim h
   |cons n ns=>exact ⟨h.1,ih ns h.2⟩
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem read_values_congr (d f:V→V→K)(E:EList V)(ns:List Nat)(h:ReadValues d E ns)
 (he:∀p∈E,f p.1 p.2=d p.1 p.2):ReadValues f E ns:=by
 induction E generalizing ns with
 |nil=>cases ns <;> exact h
 |cons e E ih=>
   cases ns with
   |nil=>exact False.elim h
   |cons n ns=>exact ⟨(he e (by simp)).trans h.1,ih ns h.2 (fun p hp=>he p (by simp[hp]))⟩
def TraceRealizes (w:V→V→Nat)(S:V→Prop)(E:EList V)(u v:V)(p:Plan):Prop:=
 ∀io c x tr,ValidTrace io p c x tr→∃d:V→V→K,PM S d∧d u v=(x:K)∧editCost w d E≤c∧IncOK io w d E∧ReadValues d E (outputValues p tr)
theorem trace_parallel (w:V→V→Nat)(S T:V→Prop)(E F:EList V)(u v:V)(p q:Plan)
 (hu:OnOverlap S T u)(hv:OnOverlap S T v)(hMeet:∀x,OnOverlap S T x→x=u∨x=v)
 (hE:Endpoints S E)(hF:Endpoints T F)
 (hp:TraceRealizes (K:=K) w S E u v p)(hq:TraceRealizes (K:=K) w T F u v q):
 TraceRealizes (K:=K) w (Union S T) (E++F) u v (.par p q):=by
 intro io c x tr ht
 cases tr with
 |leaf _|ser _ _ _ _ _=>exact False.elim ht
 |par a l r=>
   obtain ⟨ha,hl,hr⟩:=ht
   obtain ⟨d,hd,ht,hc,hInc,hV⟩:=hp io a x l hl
   obtain ⟨e,he,ht',hc',hInc',hW⟩:=hq io (c-a) x r hr
   obtain ⟨f,hf,hfS,hfT⟩:=parallel_metric hd he u v hu hv hMeet (ht.trans ht'.symm)
   have hEq:∀p∈E,f p.1 p.2=d p.1 p.2:=fun p hp=>hfS _ (hE p hp).1 _ (hE p hp).2
   have hEq':∀p∈F,f p.1 p.2=e p.1 p.2:=fun p hp=>hfT _ (hF p hp).1 _ (hF p hp).2
   refine ⟨f,hf,(hfS _ hu.1 _ hv.1).trans ht,?_,?_,?_⟩
   · rw[cost_append,cost_congr w f d E hEq,cost_congr w f e F hEq'];omega
   · exact (inc_append io w f E F).mpr ⟨(inc_congr io w f d E hEq).mpr hInc,(inc_congr io w f e F hEq').mpr hInc'⟩
   · exact read_values_append f E F _ _ (read_values_congr d f E _ hV hEq) (read_values_congr e f F _ hW hEq')
theorem trace_series (w:V→V→Nat)(S T:V→Prop)(E F:EList V)(u x v:V)(p q:Plan)
 (hu:S u)(hxS:S x)(hxT:T x)(hv:T v)(hux:u≠x)(hxv:x≠v)(huv:u≠v)
 (hMeet:∀k,OnOverlap S T k→k=x)(hE:Endpoints S E)(hF:Endpoints T F)
 (hp:TraceRealizes (K:=K) w S E u x p)(hq:TraceRealizes (K:=K) w T F x v q):
 TraceRealizes (K:=K) w (Union S T) (E++F) u v (.ser p q):=by
 intro io c t tr ht
 cases tr with
 |leaf _|par _ _ _=>exact False.elim ht
 |ser a y z l r=>
   obtain ⟨ha,hl,hr,hTri⟩:=ht
   obtain ⟨d,hd,ht,hc,hInc,hV⟩:=hp io a y l hl
   obtain ⟨e,he,ht',hc',hInc',hW⟩:=hq io (c-a) z r hr
   have hTri':Tri (d u x) (e x v) (t:K):=by
     rw[ht,ht'];unfold Tri
     obtain ⟨h1,h2,h3⟩:=hTri
     refine ⟨cast_nonneg _,cast_nonneg _,cast_nonneg _,?_,?_,?_⟩ <;>
       rw[←Semiring.natCast_add] <;> exact cast_le_iff.mpr (by omega)
   obtain ⟨f,hf,hft,hfS,hfT⟩:=series_metric hd he u x v hu hxS hxT hv hux hxv huv hMeet (t:K) hTri'
   have hEq:∀p∈E,f p.1 p.2=d p.1 p.2:=fun p hp=>hfS _ (hE p hp).1 _ (hE p hp).2
   have hEq':∀p∈F,f p.1 p.2=e p.1 p.2:=fun p hp=>hfT _ (hF p hp).1 _ (hF p hp).2
   refine ⟨f,hf,hft,?_,?_,?_⟩
   · rw[cost_append,cost_congr w f d E hEq,cost_congr w f e F hEq'];omega
   · exact (inc_append io w f E F).mpr ⟨(inc_congr io w f d E hEq).mpr hInc,(inc_congr io w f e F hEq').mpr hInc'⟩
   · exact read_values_append f E F _ _ (read_values_congr d f E _ hV hEq) (read_values_congr e f F _ hW hEq')
theorem trace_leaf_real (w:V→V→Nat)(u v:V)(ne:u≠v)(hw:0<w u v):
 TraceRealizes (K:=K) w (Two u v) [(u,v)] u v (.leaf (w u v)):=by
 intro io c x tr ht
 obtain ⟨d,hd,hT,hC,hI⟩:=(leaf_real_iff io w u v ne hw c (x:K)).mp ((integer_recovery io (.leaf (w u v)) c x).mp (trace_feasible io _ _ _ _ ht))
 refine ⟨d,hd,hT,hC,hI,?_⟩
 cases tr with
 |leaf y=>
   have hY:x=y:=ht.1
   simp only[outputValues,if_neg (show w u v≠0 by omega)]
   exact ⟨hT.trans (congrArg (fun n:Nat=>(n:K)) hY),trivial⟩
 |par _ _ _|ser _ _ _ _ _=>exact False.elim ht
theorem trace_leaf_blank (w:V→V→Nat)(u v:V)(ne:u≠v):
 TraceRealizes (K:=K) w (Two u v) [] u v (.leaf 0):=by
 intro io c x tr ht
 obtain ⟨d,hd,hT,hC,hI⟩:=(leaf_blank_iff io w u v ne c (x:K)).mp ((integer_recovery io (.leaf 0) c x).mp (trace_feasible io _ _ _ _ ht))
 refine ⟨d,hd,hT,hC,hI,?_⟩
 cases tr with
 |leaf y=>trivial
 |par _ _ _|ser _ _ _ _ _=>exact False.elim ht
theorem compile_trace_net {S:V→Prop}{A:V→V→Prop}{u v:V}{n:Nat}(h:Net S A u v n)
 (D:V→V→Prop)(w:V→V→Nat)(hSym:∀x y,D x y→D y x)(hPos:∀x y,D x y→0<w x y):
 ∃p:Plan,∃E:EList V,planLeaves p=n∧Listing A D E∧
 (∀io c (t:K),Feasible io p c t↔MetricFeasible io w S E u v c t)∧TraceRealizes (K:=K) w S E u v p:=by
 induction h with
 | @tip u v ne=>
   by_cases hD:D u v
   · refine ⟨.leaf (w u v),[(u,v)],rfl,?_,⟨fun io c t=>leaf_real_iff io w u v ne (hPos u v hD) c t,trace_leaf_real w u v ne (hPos u v hD)⟩⟩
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
   · refine ⟨.leaf 0,[],rfl,?_,⟨fun io c t=>leaf_blank_iff io w u v ne c t,trace_leaf_blank w u v ne⟩⟩
     refine ⟨?_,by simp⟩
     intro x y
     constructor
     · intro h
       rcases h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
       · exact False.elim (hD h.1)
       · exact False.elim (hD (hSym _ _ h.1))
     · intro h;obtain ⟨e,he,_⟩:=h;contradiction
 | @par S T A B u v n m l r meet dis il ir=>
   obtain ⟨p,E,hp,hE,ep,tp⟩:=il
   obtain ⟨q,F,hq,hF,eq,tq⟩:=ir
   have hL:=ends l
   have hR:=ends r
   refine ⟨.par p q,E++F,by simp[planLeaves,hp,hq],listing_merge A B D E F hE hF dis,?_,?_⟩
   · intro io c t
     rw[metric_parallel_iff io w S T E F u v ⟨hL.1,hR.1⟩ ⟨hL.2.1,hR.2.1⟩ (fun x h=>meet x h.1 h.2) (listing_endpoints l E hE) (listing_endpoints r F hF)]
     change (∃i≤c,Feasible io p i t∧Feasible io q (c-i) t)↔_
     constructor
     · intro h;obtain ⟨i,hi,h1,h2⟩:=h;exact ⟨i,hi,(ep io i t).mp h1,(eq io (c-i) t).mp h2⟩
     · intro h;obtain ⟨i,hi,h1,h2⟩:=h;exact ⟨i,hi,(ep io i t).mpr h1,(eq io (c-i) t).mpr h2⟩
   · exact trace_parallel w S T E F u v p q ⟨hL.1,hR.1⟩ ⟨hL.2.1,hR.2.1⟩ (fun x h=>meet x h.1 h.2) (listing_endpoints l E hE) (listing_endpoints r F hF) tp tq
 | @ser S T A B u v x n m l r meet ne dis il ir=>
   obtain ⟨p,E,hp,hE,ep,tp⟩:=il
   obtain ⟨q,F,hq,hF,eq,tq⟩:=ir
   have hL:=ends l
   have hR:=ends r
   refine ⟨.ser p q,E++F,by simp[planLeaves,hp,hq],listing_merge A B D E F hE hF dis,?_,?_⟩
   · intro io c t
     rw[metric_series_iff io w S T E F u x v hL.1 hL.2.1 hR.1 hR.2.1 hL.2.2 hR.2.2 ne (fun k h=>meet k h.1 h.2) (listing_endpoints l E hE) (listing_endpoints r F hF)]
     change (∃i≤c,∃a b,Feasible io p i a∧Feasible io q (c-i) b∧Tri a b t)↔_
     constructor
     · intro h;obtain ⟨i,hi,a,b,h1,h2,hT⟩:=h;exact ⟨i,hi,a,b,(ep io i a).mp h1,(eq io (c-i) b).mp h2,hT⟩
     · intro h;obtain ⟨i,hi,a,b,h1,h2,hT⟩:=h;exact ⟨i,hi,a,b,(ep io i a).mpr h1,(eq io (c-i) b).mpr h2,hT⟩
   · exact trace_series w S T E F u x v p q hL.1 hL.2.1 hR.1 hR.2.1 hL.2.2 hR.2.2 ne (fun k h=>meet k h.1 h.2) (listing_endpoints l E hE) (listing_endpoints r F hF) tp tq
end GilbertTraceGraph
#print axioms GilbertTraceGraph.compile_trace_net
