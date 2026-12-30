import GilbertWalkMetric
import GilbertIntervalConnection
namespace GilbertWidthGraphRepair
open Lean.Grind GilbertQ3 GilbertWidthCompletion GilbertMetricGlue GilbertPlanMetric GilbertBagElimination GilbertWalkMetric
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
variable {V:Type} [DecidableEq V]
noncomputable def capWeight (l:V→V→K):EList V→K
 |[]=>0
 |p::E=>maxK (l p.1 p.2) (capWeight l E)
omit [DecidableEq V] in
theorem capWeight_nonneg (l:V→V→K)(E:EList V):0≤capWeight l E:=by
 induction E with
 |nil=>change (0:K)≤0;grind
 |cons p E ih=>exact Std.le_trans ih (max_ge _ _).2
omit [DecidableEq V] in
theorem capWeight_bound (l:V→V→K)(E:EList V)(p:V×V)(hp:p∈E):l p.1 p.2≤capWeight l E:=by
 induction E with
 |nil=>contradiction
 |cons q E ih=>
   rcases List.mem_cons.mp hp with h|h
   · subst q;exact (max_ge _ _).1
   · exact Std.le_trans (ih h) (max_ge _ _).2
def WalkRepair (io:Bool)(w:V→V→Nat)(D:V→V→Prop)(E:EList V)(c:Nat):Prop:=
 ∃l:V→V→K,(∀x y,D x y→0<l x y)∧(∀x y,D x y→l x y=l y x)∧Consistent D l∧editCost w l E≤c∧IncOK io w l E
omit [DecidableEq V] in
theorem graph_positive_iff (io:Bool)(w:V→V→Nat)(D:V→V→Prop)(S:V→Prop)(L:List V)(E:EList V)(c:Nat)
 (hD:∀x y,D x y→S x∧S y∧x≠y)(hSym:∀x y,D x y→D y x)(hPos:∀x y,D x y→0<w x y)
 (hL:∀x,S x→x∈L)(hList:Listing D D E):
 WalkRepair (K:=K) io w D E c↔PositiveRepair (K:=K) io w S E c:=by
 have hEdges:∀e∈E,D e.1 e.2:=fun e he=>((hList.1 _ _).mpr ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩).1
 have hEnd:Endpoints S E:=fun e he=>⟨(hD _ _ (hEdges e he)).1,(hD _ _ (hEdges e he)).2.1⟩
 have hW:∀p∈E,p.1≠p.2∧1≤w p.1 p.2:=fun p hp=>⟨(hD _ _ (hEdges p hp)).2.2,hPos _ _ (hEdges p hp)⟩
 constructor
 · intro h
   obtain ⟨l,hp,hs,hCon,hc,hInc⟩:=h
   let cap:=capWeight l E
   have hCap:∀x y,D x y→l x y≤cap:=by
     intro x y he
     obtain ⟨p,hp,hEq⟩:=(hList.1 x y).mp ⟨he,he⟩
     have H:=capWeight_bound l E p hp
     rcases hEq with ⟨hx,hy⟩|⟨hx,hy⟩
     · rwa[hx,hy]
     · rw[hs x y he,hx,hy]
       exact H
   have hDE:∀x y,D x y→S x∧S y:=fun x y h=>⟨(hD x y h).1,(hD x y h).2.1⟩
   let d:=distance (D:=D) l cap L
   have hd:PM S d:=distance_PM hDE hSym L hL l (fun x y h=>Std.le_of_lt (hp x y h)) hs cap (capWeight_nonneg l E)
   have hEq:∀e∈E,d e.1 e.2=l e.1 e.2:=fun e he=>distance_edge hDE L hL l (fun x y h=>Std.le_of_lt (hp x y h)) cap hCap hCon _ _ (hEdges e he)
   have hc':editCost w d E≤c:=by rw[cost_congr w d l E hEq];exact hc
   have hi':IncOK io w d E:=(inc_congr io w d l E hEq).mpr hInc
   exact ⟨floorOne d,floorOne_PM hd,floorOne_pos d,Std.le_trans (floor_cost_le w d E hW) hc',floor_preserves_inc hd io w E hEnd hi'⟩
 · intro h
   obtain ⟨d,hd,hp,hc,hInc⟩:=h
   refine ⟨d,?_,?_,?_,hc,hInc⟩
   · intro x y he
     have H:=hp x y (hD x y he).2.2
     grind
   · intro x y he
     exact hd.symm _ (hD x y he).1 _ (hD x y he).2.1
   · exact PM_walk (fun x y h=>⟨(hD x y h).1,(hD x y h).2.1⟩) d d hd (fun _ _ _=>rfl)
omit [DecidableEq V] in
theorem table_nonempty_iff (io:Bool)(p:Plan)(C c:Nat)(hc:c≤C):
 (∃t:K,Contains (read (table io p C) c) t)↔read (table io p C) c≠[]:=by
 constructor
 · intro h h0
   obtain ⟨t,i,hi,hM⟩:=h
   rw[h0] at hi
   contradiction
 · intro h
   cases he:read (table io p C) c with
   |nil=>exact False.elim (h he)
   |cons i L=>
     have hi:i∈read (table io p C) c:=by rw[he];simp
     have hG:=row_good (K:=K) io p C c hc i hi
     exact ⟨(i.lo:K),i,by simp,left_mem i hG⟩
omit [DecidableEq V] in
theorem leaves_eq (p:Plan):planLeaves p=GilbertIntervalConnection.leaves p:=by
 induction p with
 |leaf w=>rfl
 |par p q ih ih'=>simp[planLeaves,GilbertIntervalConnection.leaves,ih,ih']
 |ser p q ih ih'=>simp[planLeaves,GilbertIntervalConnection.leaves,ih,ih']
theorem bag_width_evaluator {L:List (List V)}(h:Ordered L)(D:V→V→Prop)(w:V→V→Nat)
 (hD:SubE D (Edges L))(hSym:∀x y,D x y→D y x)(hPos:∀x y,D x y→0<w x y):
 ∃p:Plan,∃E:EList V,Listing D D E∧
 (∀io c,WalkRepair (K:=K) io w D E c↔read (table io p c) c≠[])∧
 (∀io C,((List.range (C+1)).map (fun c=>(read (table io p C) c).length)).sum≤planLeaves p*(C+1))∧
 (planLeaves p=1∨∃k:Nat,∃U:List V,U.Nodup∧U.length=k∧(∀x,Vertices L x↔x∈U)∧planLeaves p+3=2*k):=by
 have hDE:∀x y,D x y→Vertices L x∧Vertices L y∧x≠y:=by
   intro x y he
   obtain ⟨B,hB,hx,hy,hn⟩:=hD x y he
   exact ⟨⟨B,hB,hx⟩,⟨B,hB,hy⟩,hn⟩
 rcases graph_eliminate h D hD with hEmpty|⟨k,hElim⟩
 · refine ⟨.leaf 0,[],?_,?_,?_,Or.inl rfl⟩
   · refine ⟨?_,by simp⟩
     intro x y
     constructor
     · intro he;exact False.elim (hEmpty x y he.1)
     · intro he;obtain ⟨e,he,_⟩:=he;contradiction
   · intro io c
     constructor
     · intro _
       rw[row_leaf io 0 c c (Nat.le_refl _)]
       simp
     · intro _
       refine ⟨fun _ _=>0,?_,?_,?_,by simp[editCost],?_⟩
       · intro x y he;exact False.elim (hEmpty x y he)
       · intro x y he;exact False.elim (hEmpty x y he)
       · intro x y he;exact False.elim (hEmpty x y he)
       · intro hi e he;contradiction
   · intro io C
     rw[leaves_eq]
     exact GilbertIntervalConnection.literal_record_bound io (.leaf 0) C (0:K)
 · obtain ⟨p,E,hP,hList,hEval⟩:=width_two_evaluator (K:=K) hElim w hSym hPos
   obtain ⟨U,hN,hU,hCov⟩:=elim_vertex_listing hElim
   refine ⟨p,E,hList,?_,?_,Or.inr ⟨k,U,hN,hU,hCov,hP⟩⟩
   · intro io c
     exact (graph_positive_iff io w D (Vertices L) U E c hDE hSym hPos (fun x hx=>(hCov x).mp hx) hList).trans ((hEval io c).trans (table_nonempty_iff (K:=K) io p c c (Nat.le_refl _)))
   · intro io C
     rw[leaves_eq]
     exact GilbertIntervalConnection.literal_record_bound io p C (0:K)
end GilbertWidthGraphRepair
#print axioms GilbertWidthGraphRepair.graph_positive_iff
#print axioms GilbertWidthGraphRepair.bag_width_evaluator
