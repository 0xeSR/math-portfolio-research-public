import GilbertTraceGraph
namespace GilbertReturnedRepair
open Lean.Grind GilbertQ3 GilbertWidthCompletion GilbertMetricGlue GilbertPlanMetric GilbertBagElimination GilbertWalkMetric GilbertWidthGraphRepair GilbertIntegerRepair GilbertOptimalRepair GilbertDPBacktrack GilbertTraceGraph
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
variable {V:Type} [DecidableEq V]
def lookupWeight : EList V→List Nat→V→V→Nat
 |e::E,n::ns,x,y=>if (x=e.1∧y=e.2)∨(x=e.2∧y=e.1) then n else lookupWeight E ns x y
 |_,_,_,_=>1
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lookup_eq {S:V→Prop}(d:V→V→K)(hd:PM S d)(E:EList V)(ns:List Nat)(hV:ReadValues d E ns)(hE:Endpoints S E)
 (x y:V)(he:∃e∈E,Edge e.1 e.2 x y):
 (lookupWeight E ns x y:K)=d x y:=by
 induction E generalizing ns with
 |nil=>obtain ⟨e,he,_⟩:=he;contradiction
 |cons e E ih=>
   cases ns with
   |nil=>exact False.elim hV
   |cons n ns=>
     by_cases hMatch:(x=e.1∧y=e.2)∨(x=e.2∧y=e.1)
     · unfold lookupWeight
       rw[if_pos hMatch]
       have h0:d e.1 e.2=(n:K):=hV.1
       rcases hMatch with ⟨hx,hy⟩|⟨hx,hy⟩
       · rw[hx,hy,h0]
       · rw[hx,hy,hd.symm e.2 (hE e (by simp)).2 e.1 (hE e (by simp)).1,h0]
     · unfold lookupWeight
       rw[if_neg hMatch]
       obtain ⟨p,hp,hP⟩:=he
       have hP':p∈E:=by
         rcases List.mem_cons.mp hp with he|he
         · subst p;exact False.elim (hMatch hP)
         · exact he
       exact ih ns hV.2 (fun p hp=>hE p (by simp[hp])) ⟨p,hP',hP⟩
omit [DecidableEq V] in
theorem ceil_cast_clip (M n:Nat):ceilNat (K:=K) M (n:K)=min M n:=by
 by_cases h:n≤M
 · rw[Nat.min_eq_right h,ceil_cast_fixed _ _ h]
 · have hm:M≤n:=by omega
   have hM:(M:K)≤(n:K):=cast_le_iff.mpr hm
   have H:=ceil_spec M (n:K)
   rw[min_right_eq _ _ hM] at H
   have h1:M≤ceilNat M (n:K):=cast_le_iff.mp H.1
   rw[Nat.min_eq_left hm]
   exact Nat.le_antisymm (ceil_bound _ _) h1
def clampOutput (M:Nat)(ns:List Nat):List Nat:=ns.map (fun n=>min M (max 1 n))
omit [DecidableEq V] in
theorem read_clamped (d:V→V→K)(M:Nat)(E:EList V)(ns:List Nat)(hV:ReadValues d E ns)(hNe:∀e∈E,e.1≠e.2):
 ReadValues (roundMetric M (floorOne d)) E (clampOutput M ns):=by
 induction E generalizing ns with
 |nil=>cases ns with |nil=>trivial |cons n ns=>exact False.elim hV
 |cons e E ih=>
   cases ns with
   |nil=>exact False.elim hV
   |cons n ns=>
     refine ⟨?_,ih ns hV.2 (fun p hp=>hNe p (by simp[hp]))⟩
     have hE:=hNe e (by simp)
     have h0:d e.1 e.2=(n:K):=hV.1
     have hF:floorOne d e.1 e.2=(max 1 n:Nat):=by
       unfold floorOne
       rw[if_neg hE,h0,cast_max,Semiring.natCast_one]
     change roundMetric M (floorOne d) e.1 e.2=((min M (max 1 n):Nat):K)
     unfold roundMetric
     rw[hF,ceil_cast_clip]
def repairValues (w:V→V→Nat)(E:EList V)(io:Bool)(p:Plan):Option (Nat×List Nat):=do
 let c←optimalBudget io p E.length
 let i←(GilbertQ3.read (table io p E.length) c).head?
 let tr←recover io p c i.lo
 pure (c,clampOutput (maxInput w E) (outputValues p tr))
theorem reconstruct_net {S:V→Prop}{A D:V→V→Prop}{u v:V}{n:Nat}(hN:Net S A u v n)(hSub:SubE D A)
 (w:V→V→Nat)(hSym:∀x y,D x y→D y x)(hPos:∀x y,D x y→0<w x y)(U:List V)(hU:∀x,S x→x∈U):
 ∃p:Plan,∃E:EList V,planLeaves p=n∧Listing D D E∧
 ∀io,∃c:Nat,∃ns:List Nat,repairValues w E io p=some (c,ns)∧ns.length=E.length∧c≤E.length∧
   let l:=lookupWeight E ns
   (∀x y,D x y→1≤l x y∧l x y≤maxInput w E)∧
   (∀x y,D x y→l x y=l y x)∧
   Consistent D (fun x y=>(l x y:K))∧editCost w (fun x y=>(l x y:K)) E=c∧IncOK io w (fun x y=>(l x y:K)) E∧
   (∀b:Nat,WalkRepair (K:=K) io w D E b↔c≤b):=by
 obtain ⟨p,E,hP,hList,hEval,hTrace⟩:=compile_trace_net (K:=K) hN D w hSym hPos
 have hL:Listing D D E:=by
   refine ⟨?_,hList.2⟩
   intro x y
   constructor
   · intro h;exact (hList.1 _ _).mp ⟨h.1,hSub _ _ h.2⟩
   · intro h;have H:=(hList.1 _ _).mpr h;exact ⟨H.1,H.1⟩
 have hDE:∀x y,D x y→S x∧S y∧x≠y:=fun x y hd=>inside hN x y (hSub x y hd)
 have hE:=listing_endpoints hN E hList
 have hEdge:∀e∈E,D e.1 e.2:=fun e he=>((hL.1 _ _).mpr ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩).1
 have hW:∀e∈E,e.1≠e.2∧1≤w e.1 e.2:=fun e he=>⟨(hDE _ _ (hEdge e he)).2.2,hPos _ _ (hEdge e he)⟩
 have hDec:∀io c,WalkRepair (K:=K) io w D E c↔GilbertQ3.read (table io p c) c≠[]:=by
   intro io c
   rw[graph_positive_iff io w D S U E c hDE hSym hPos hU hL,←metric_feasible_positive io w S E u v c hE hW,←table_nonempty_iff (K:=K) io p c c (Nat.le_refl _)]
   constructor
   · intro h;obtain ⟨t,ht⟩:=h
     exact ⟨t,(table_correct io p c c (Nat.le_refl _) t).mpr ((hEval io c t).mpr ht)⟩
   · intro h;obtain ⟨t,ht⟩:=h
     exact ⟨t,(hEval io c t).mp ((table_correct io p c c (Nat.le_refl _) t).mp ht)⟩
 refine ⟨p,E,hP,hL,?_⟩
 intro io
 let C:=E.length
 have hC:GilbertQ3.read (table io p C) C≠[]:=(hDec io C).mp (trivial_repair io w D E (fun x y hd=>(hDE x y hd).2.2))
 have hScan:∃c,optimalBudget io p C=some c:=by
   cases he:optimalBudget io p C with
   |none=>exact False.elim (hC ((scan_none _).mp he C))
   |some c=>exact ⟨c,rfl⟩
 obtain ⟨c,hc⟩:=hScan
 have hSc:=(scan_some (table io p C) c).mp hc
 have hcc:c≤C:=by have H:=nonempty_index hSc.1;rw[table_length] at H;omega
 have hRep:WalkRepair (K:=K) io w D E c:=(hDec io c).mpr ((row_capacity_invariant (0:K) io p C c hcc).mp hSc.1)
 have hMin:∀b:Nat,WalkRepair (K:=K) io w D E b↔c≤b:=by
   intro b;constructor
   · intro hR
     apply Classical.byContradiction
     intro hh
     have hb:b<c:=by omega
     have H: GilbertQ3.read (table io p C) b≠[]:=(row_capacity_invariant (0:K) io p C b (by omega)).mpr ((hDec io b).mp hR)
     exact H (hSc.2 b hb)
   · intro hb
     obtain ⟨l,h1,h2,h3,h4,h5⟩:=hRep
     exact ⟨l,h1,h2,h3,Nat.le_trans h4 hb,h5⟩
 cases he:GilbertQ3.read (table io p C) c with
 |nil=>exact False.elim (hSc.1 he)
 |cons i I=>
   have hi:i∈GilbertQ3.read (table io p C) c:=by rw[he];simp
   have hG:=row_good (K:=K) io p C c hcc i hi
   have hF:Feasible io p c (i.lo:K):=(table_correct io p C c hcc _).mp ⟨i,hi,left_mem i hG⟩
   have hNF:NFeasible io p c i.lo:=(integer_recovery (K:=K) io p c i.lo).mpr hF
   obtain ⟨tr,htr⟩:=recover_complete (0:K) io p c i.lo hNF
   have ht:=recover_sound (0:K) io p c i.lo tr htr
   obtain ⟨d,hd,hTerminal,hCost,hInc,hVals⟩:=hTrace io c i.lo tr ht
   let M:=maxInput w E
   let ns:=clampOutput M (outputValues p tr)
   let f:=roundMetric M (floorOne d)
   have hM:1≤M:=maxInput_pos w E
   have hWM:∀e∈E,w e.1 e.2≤M:=maxInput_bound w E
   have hf:PM S f:=round_PM (floorOne_PM hd) M
   have hfPos:∀x y,x≠y→1≤f x y:=round_positive M hM _ (floorOne_pos d)
   have hfInc:IncOK io w f E:=round_inc M _ io w E hWM (floor_preserves_inc hd io w E hE hInc)
   have hfCost:editCost w f E≤c:=Std.le_trans (round_edit_cost M _ w E hWM) (Std.le_trans (floor_cost_le w d E hW) hCost)
   have hRead:ReadValues f E ns:=read_clamped d M E _ hVals (fun e he=>(hW e he).1)
   let l:=lookupWeight E ns
   have hEq:∀x y,D x y→(l x y:K)=f x y:=fun x y he=>lookup_eq f hf E ns hRead hE x y ((hL.1 x y).mp ⟨he,he⟩)
   have hEqE:∀e∈E,(l e.1 e.2:K)=f e.1 e.2:=fun e he=>hEq _ _ (hEdge e he)
   have hLI:IncOK io w (fun x y=>(l x y:K)) E:=(inc_congr io w (fun x y=>(l x y:K)) f E hEqE).mpr hfInc
   have hLC:editCost w (fun x y=>(l x y:K)) E≤c:=by rw[cost_congr w _ f E hEqE];exact hfCost
   have hLP:∀x y,D x y→1≤l x y∧l x y≤M:=by
     intro x y he
     have H:=hfPos x y (hDE x y he).2.2
     rw[←hEq x y he] at H
     have H1:((1:Nat):K)≤(l x y:K):=by simpa only[Semiring.natCast_one] using H
     have H2:(l x y:K)≤(M:K):=by rw[hEq x y he];exact cast_le_iff.mpr (ceil_bound M _)
     exact ⟨cast_le_iff.mp H1,cast_le_iff.mp H2⟩
   have hLS:∀x y,D x y→l x y=l y x:=by
     intro x y he
     have H:((l x y:Nat):K)=(l y x:K):=by rw[hEq x y he,hEq y x (hSym x y he),hf.symm x (hDE x y he).1 y (hDE x y he).2.1]
     exact Nat.le_antisymm (cast_le_iff.mp (Std.le_of_eq H)) (cast_le_iff.mp (Std.le_of_eq H.symm))
   have hLCon:Consistent D (fun x y=>(l x y:K)):=PM_walk (fun x y he=>⟨(hDE x y he).1,(hDE x y he).2.1⟩) _ f hf (fun x y he=>(hEq x y he).symm)
   have hLR:WalkRepair (K:=K) io w D E (editCost w (fun x y=>(l x y:K)) E):=by
     refine ⟨fun x y=>(l x y:K),?_,?_,hLCon,Nat.le_refl _,hLI⟩
     · intro x y he
       have H:((1:Nat):K)≤(l x y:K):=cast_le_iff.mpr (hLP x y he).1
       rw[Semiring.natCast_one] at H;grind
     · intro x y he;change (l x y:K)=(l y x:K);rw[hLS x y he]
   have hExact:=Nat.le_antisymm hLC ((hMin _).mp hLR)
   refine ⟨c,ns,?_,(read_values_length f E ns hRead).symm,hcc,hLP,hLS,hLCon,hExact,hLI,hMin⟩
   unfold repairValues
   change (do let c←optimalBudget io p C;let i←(GilbertQ3.read (table io p C) c).head?;let tr←recover io p c i.lo;pure (c,clampOutput M (outputValues p tr)))=some (c,ns)
   simp[hc,he,htr,ns]

theorem reconstruct_bags {L:List (List V)}(h:Ordered L)(D:V→V→Prop)(w:V→V→Nat)
 (hD:SubE D (Edges L))(hSym:∀x y,D x y→D y x)(hPos:∀x y,D x y→0<w x y):
 ∃p:Plan,∃E:EList V,Listing D D E∧
 (∀io,∃c:Nat,∃ns:List Nat,repairValues w E io p=some (c,ns)∧ns.length=E.length∧c≤E.length∧
   let l:=lookupWeight E ns
   (∀x y,D x y→1≤l x y∧l x y≤maxInput w E)∧
   (∀x y,D x y→l x y=l y x)∧
   Consistent D (fun x y=>(l x y:K))∧editCost w (fun x y=>(l x y:K)) E=c∧IncOK io w (fun x y=>(l x y:K)) E∧
   (∀b:Nat,WalkRepair (K:=K) io w D E b↔c≤b))∧
 (∀io C,((List.range (C+1)).map (fun c=>(GilbertQ3.read (table io p C) c).length)).sum≤planLeaves p*(C+1))∧
 (planLeaves p=1∨∃k:Nat,∃U:List V,U.Nodup∧U.length=k∧(∀x,Vertices L x↔x∈U)∧planLeaves p+3=2*k):=by
 rcases graph_eliminate h D hD with hEmpty|⟨k,hElim⟩
 · refine ⟨.leaf 0,[],?_,?_,?_,Or.inl rfl⟩
   · refine ⟨?_,by simp⟩
     intro x y;constructor
     · intro he;exact False.elim (hEmpty x y he.1)
     · intro he;obtain ⟨e,he,_⟩:=he;contradiction
   · intro io
     refine ⟨0,[],?_,rfl,Nat.le_refl _,?_,?_,?_,rfl,?_,?_⟩
     · cases io <;> rfl
     · intro x y he;exact False.elim (hEmpty x y he)
     · intro x y he;exact False.elim (hEmpty x y he)
     · intro x y he;exact False.elim (hEmpty x y he)
     · intro hi e he;contradiction
     · intro b
       constructor
       · intro _;omega
       · intro _
         refine ⟨fun _ _=>0,?_,?_,?_,by simp[editCost],?_⟩
         · intro x y he;exact False.elim (hEmpty x y he)
         · intro x y he;exact False.elim (hEmpty x y he)
         · intro x y he;exact False.elim (hEmpty x y he)
         · intro hi e he;contradiction
   · intro io C
     rw[leaves_eq]
     exact GilbertIntervalConnection.literal_record_bound io (.leaf 0) C (0:K)
 · obtain ⟨A,u,v,n,hNet,hSub,hSize⟩:=completion hElim
   obtain ⟨U,hNU,hLU,hC⟩:=elim_vertex_listing hElim
   obtain ⟨p,E,hP,hList,hResult⟩:=reconstruct_net (K:=K) hNet hSub w hSym hPos U (fun x hx=>(hC x).mp hx)
   refine ⟨p,E,hList,hResult,?_,Or.inr ⟨k,U,hNU,hLU,hC,by rw[hP,hSize]⟩⟩
   intro io C
   rw[leaves_eq]
   exact GilbertIntervalConnection.literal_record_bound io p C (0:K)
end GilbertReturnedRepair
#print axioms GilbertReturnedRepair.reconstruct_net
#print axioms GilbertReturnedRepair.reconstruct_bags
