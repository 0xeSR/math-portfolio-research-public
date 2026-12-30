import GilbertIntegerRepair
namespace GilbertOptimalRepair
open Lean.Grind GilbertQ3 GilbertWidthCompletion GilbertBagElimination GilbertPlanMetric GilbertWalkMetric GilbertWidthGraphRepair GilbertIntegerRepair
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
variable {V:Type} [DecidableEq V]
def maxInput (w:V→V→Nat):EList V→Nat
 |[]=>1
 |e::E=>max (w e.1 e.2) (maxInput w E)
omit [DecidableEq V] in
theorem maxInput_pos (w:V→V→Nat)(E:EList V):1≤maxInput w E:=by
 induction E with
 |nil=>change 1≤1;omega
 |cons e E ih=>exact Nat.le_trans ih (Nat.le_max_right _ _)
omit [DecidableEq V] in
theorem maxInput_bound (w:V→V→Nat)(E:EList V)(e:V×V)(he:e∈E):w e.1 e.2≤maxInput w E:=by
 induction E with
 |nil=>contradiction
 |cons p E ih=>
   rcases List.mem_cons.mp he with rfl|he
   · exact Nat.le_max_left _ _
   · exact Nat.le_trans (ih he) (Nat.le_max_right _ _)
omit [DecidableEq V] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem editCost_length (w:V→V→Nat)(d:V→V→K)(E:EList V):editCost w d E≤E.length:=by
 induction E with
 |nil=>simp[editCost]
 |cons e E ih=>simp only[editCost,List.length_cons];split <;> omega
omit [DecidableEq V] in
theorem trivial_repair (io:Bool)(w:V→V→Nat)(D:V→V→Prop)(E:EList V)(hNe:∀x y,D x y→x≠y):
 WalkRepair (K:=K) io w D E E.length:=by
 let M:=maxInput w E
 have hM:1≤M:=maxInput_pos w E
 have hM0:0<(M:K):=by
   have H:((1:Nat):K)≤(M:K):=cast_le_iff.mpr hM
   rw[Semiring.natCast_one] at H;grind
 let d:V→V→K:=fun _ _=>(M:K)
 refine ⟨d,fun _ _ _=>hM0,fun _ _ _=>rfl,?_,editCost_length w d E,?_⟩
 · intro x y he p
   cases p with
   |nil a=>exact False.elim (hNe _ _ he rfl)
   | @cons x z y e q=>
     have H:=weight_nonneg d (fun _ _ _=>Std.le_of_lt hM0) q
     change (M:K)≤(M:K)+walkWeight d q
     grind
 · intro hi e he
   exact cast_le_iff.mpr (maxInput_bound w E e he)
def firstNonempty : List (List Bin)→Option Nat
 |[]=>none
 |r::rs=>if r=[] then (firstNonempty rs).map Nat.succ else some 0
theorem scan_some (rows:List (List Bin))(c:Nat):
 firstNonempty rows=some c↔GilbertQ3.read rows c≠[]∧∀a<c,GilbertQ3.read rows a=[]:=by
 induction rows generalizing c with
 |nil=>simp[firstNonempty,GilbertQ3.read]
 |cons r rs ih=>
   by_cases hr:r=[]
   · cases c with
     |zero=>simp[firstNonempty,hr,GilbertQ3.read]
     |succ c=>
       have H: (firstNonempty rs).map Nat.succ=some (c+1)↔firstNonempty rs=some c:=by
         cases h:firstNonempty rs with
         |none=>simp
         |some k=>simp
       rw[firstNonempty,if_pos hr,H,ih]
       constructor
       · intro h
         refine ⟨by simpa[GilbertQ3.read] using h.1,?_⟩
         intro a ha
         cases a with
         |zero=>simp[GilbertQ3.read,hr]
         |succ a=>have h0:=h.2 a (by omega);simpa[GilbertQ3.read] using h0
       · intro h
         refine ⟨by simpa[GilbertQ3.read] using h.1,?_⟩
         intro a ha
         have h0:=h.2 (a+1) (by omega)
         simpa[GilbertQ3.read] using h0
   · cases c with
     |zero=>simp[firstNonempty,hr,GilbertQ3.read]
     |succ c=>
       rw[firstNonempty,if_neg hr]
       constructor
       · intro h;have H:=Option.some.inj h;omega
       · intro h
         have h0:=h.2 0 (by omega)
         simp[GilbertQ3.read] at h0
         exact False.elim (hr h0)
theorem scan_none (rows:List (List Bin)):firstNonempty rows=none↔∀c,GilbertQ3.read rows c=[]:=by
 constructor
 · intro h c
   induction c using Nat.strongRecOn with
   |ind c ih=>
     by_cases he:GilbertQ3.read rows c=[]
     · exact he
     · have H:GilbertQ3.read rows c≠[]∧∀a<c,GilbertQ3.read rows a=[]:=⟨he,fun a ha=>ih a ha⟩
       have hS: firstNonempty rows=some c:=(scan_some rows c).mpr H
       rw[h] at hS
       contradiction
 · intro h
   cases he:firstNonempty rows with
   |none=>rfl
   |some c=>exact False.elim ((scan_some rows c).mp he |>.1 (h c))
theorem table_length (io:Bool)(p:Plan)(C:Nat):(table io p C).length=C+1:=by cases p <;> simp[table]
theorem nonempty_index {rows:List (List Bin)}{c:Nat}(h:GilbertQ3.read rows c≠[]):c<rows.length:=by
 apply Classical.byContradiction
 intro hn
 apply h
 unfold GilbertQ3.read
 rw[List.getElem?_eq_none (by omega)]
 rfl
def optimalBudget (io:Bool)(p:Plan)(C:Nat):Option Nat:=firstNonempty (table io p C)
omit [DecidableEq V] in
theorem row_capacity_invariant (_field:K)(io:Bool)(p:Plan)(C c:Nat)(hc:c≤C):
 (GilbertQ3.read (table io p C) c≠[])↔GilbertQ3.read (table io p c) c≠[]:=by
 rw[←table_nonempty_iff (K:=K) io p C c hc,←table_nonempty_iff (K:=K) io p c c (Nat.le_refl _)]
 constructor
 · intro h;obtain ⟨t,ht⟩:=h
   exact ⟨t,(table_correct io p c c (Nat.le_refl _) t).mpr ((table_correct io p C c hc t).mp ht)⟩
 · intro h;obtain ⟨t,ht⟩:=h
   exact ⟨t,(table_correct io p C c hc t).mpr ((table_correct io p c c (Nat.le_refl _) t).mp ht)⟩
theorem bag_optimal_integral {L:List (List V)}(h:Ordered L)(D:V→V→Prop)(w:V→V→Nat)
 (hD:SubE D (Edges L))(hSym:∀x y,D x y→D y x)(hPos:∀x y,D x y→0<w x y):
 ∃p:Plan,∃E:EList V,Listing D D E∧
 (∀io,∃c:Nat,optimalBudget io p E.length=some c∧c≤E.length∧
   IntegralRepair (K:=K) io w D E c (maxInput w E)∧
   (∀b:Nat,WalkRepair (K:=K) io w D E b↔c≤b)∧
   ∃l:V→V→Nat,(∀x y,D x y→1≤l x y∧l x y≤maxInput w E)∧
    (∀x y,D x y→l x y=l y x)∧Consistent D (fun x y=>(l x y:K))∧
    editCost w (fun x y=>(l x y:K)) E=c∧IncOK io w (fun x y=>(l x y:K)) E)∧
 (∀io C,((List.range (C+1)).map (fun c=>(GilbertQ3.read (table io p C) c).length)).sum≤planLeaves p*(C+1)):=
 by
 obtain ⟨p,E,hList,hEval,hCount,hSize⟩:=bag_width_evaluator (K:=K) h D w hD hSym hPos
 let S:=Vertices L
 let U:=L.flatten
 have hSU:∀x,S x→x∈U:=by
   intro x hx
   obtain ⟨B,hB,hx⟩:=hx
   exact List.mem_flatten.mpr ⟨B,hB,hx⟩
 have hDE:∀x y,D x y→S x∧S y∧x≠y:=by
   intro x y he
   obtain ⟨B,hB,hx,hy,hn⟩:=hD x y he
   exact ⟨⟨B,hB,hx⟩,⟨B,hB,hy⟩,hn⟩
 have hW:∀e∈E,w e.1 e.2≤maxInput w E:=maxInput_bound w E
 refine ⟨p,E,hList,?_,hCount⟩
 intro io
 let C:=E.length
 have hC:GilbertQ3.read (table io p C) C≠[]:=(hEval io C).mp (trivial_repair io w D E (fun x y he=>(hDE x y he).2.2))
 have hScan:∃c,optimalBudget io p C=some c:=by
   cases he:optimalBudget io p C with
   |none=>
     have H: firstNonempty (table io p C)=none:=he
     exact False.elim (hC ((scan_none _).mp H C))
   |some c=>exact ⟨c,rfl⟩
 obtain ⟨c,hc⟩:=hScan
 have hSc:= (scan_some (table io p C) c).mp hc
 have hcc:c≤C:=by have H:=nonempty_index hSc.1;rw[table_length] at H;omega
 have hRep:WalkRepair (K:=K) io w D E c:=(hEval io c).mpr ((row_capacity_invariant (0:K) io p C c hcc).mp hSc.1)
 have hInt:IntegralRepair (K:=K) io w D E c (maxInput w E):=(positive_integral_iff io w D S U E c _ hDE hSym hPos hSU hList (maxInput_pos w E) hW).mp hRep
 have hMin:∀b:Nat,WalkRepair (K:=K) io w D E b↔c≤b:=by
   intro b
   constructor
   · intro hR
     apply Classical.byContradiction
     intro hh
     have hb:b<c:=by omega
     have hbC:b≤C:=by omega
     have H:GilbertQ3.read (table io p C) b≠[]:=(row_capacity_invariant (0:K) io p C b hbC).mpr ((hEval io b).mp hR)
     exact H (hSc.2 b hb)
   · intro hb
     obtain ⟨l,h1,h2,h3,h4,h5⟩:=hRep
     exact ⟨l,h1,h2,h3,Nat.le_trans h4 hb,h5⟩
 refine ⟨c,hc,hcc,hInt,hMin,?_⟩
 obtain ⟨l,hp,hs,hCon,hCost,hInc⟩:=hInt
 have hR:WalkRepair (K:=K) io w D E (editCost w (fun x y=>(l x y:K)) E):=by
   apply (positive_integral_iff io w D S U E _ _ hDE hSym hPos hSU hList (maxInput_pos w E) hW).mpr
   exact ⟨l,hp,hs,hCon,Nat.le_refl _,hInc⟩
 have hEx:=Nat.le_antisymm hCost ((hMin _).mp hR)
 exact ⟨l,hp,hs,hCon,hEx,hInc⟩
end GilbertOptimalRepair
#print axioms GilbertOptimalRepair.bag_optimal_integral
