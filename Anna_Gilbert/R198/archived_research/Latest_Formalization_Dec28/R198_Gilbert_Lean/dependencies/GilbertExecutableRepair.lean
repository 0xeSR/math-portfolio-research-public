import GilbertReturnedRepair
import GilbertBagCompiler
import GilbertTreeToPlan
namespace GilbertExecutableRepair
open Lean.Grind GilbertQ3 GilbertWidthCompletion GilbertMetricGlue GilbertPlanMetric GilbertBagElimination GilbertWalkMetric GilbertWidthGraphRepair GilbertIntegerRepair GilbertOptimalRepair GilbertDPBacktrack GilbertTraceGraph GilbertReturnedRepair GilbertTreeCompiler GilbertBagCompiler GilbertTreeToPlan
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
variable {V:Type} [DecidableEq V]
theorem reconstruct_given {S:V→Prop}{A D:V→V→Prop}{u v:V}{n:Nat}(hN:Net S A u v n)(hSub:SubE D A)
 (w:V→V→Nat)(hSym:∀x y,D x y→D y x)(hPos:∀x y,D x y→0<w x y)(U:List V)(hU:∀x,S x→x∈U)
 (p:Plan)(E:EList V)(hList:Listing A D E)(hEval:∀io c (x:K),Feasible io p c x↔MetricFeasible io w S E u v c x)(hTrace:TraceRealizes (K:=K) w S E u v p):
 Listing D D E∧∀io,∃c:Nat,∃ns:List Nat,repairValues w E io p=some (c,ns)∧ns.length=E.length∧c≤E.length∧
   let l:=lookupWeight E ns
   (∀x y,D x y→1≤l x y∧l x y≤maxInput w E)∧
   (∀x y,D x y→l x y=l y x)∧
   Consistent D (fun x y=>(l x y:K))∧editCost w (fun x y=>(l x y:K)) E=c∧IncOK io w (fun x y=>(l x y:K)) E∧
   (∀b:Nat,WalkRepair (K:=K) io w D E b↔c≤b):=by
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
 refine ⟨hL,?_⟩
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


structure RepairResult (V:Type) where
 p:Plan
 edges:EList V
 budget:Nat
 values:List Nat
def repairBags (L:List (List V))(adj:V→V→Bool)(w:V→V→Nat)(io:Bool):Option (RepairResult V):=do
 let s←compileBags L
 match s with
 |.empty|.single _=>pure ⟨.leaf 0,[],0,[]⟩
 |.full t=>
   let p:=toPlan adj w t
   let E:=toEdges adj t
   let (c,ns)←repairValues w E io p
   pure ⟨p,E,c,ns⟩
def ResultCorrect (w:V→V→Nat)(D:V→V→Prop)(io:Bool)(r:RepairResult V):Prop:=
 Listing D D r.edges∧r.values.length=r.edges.length∧r.budget≤r.edges.length∧
 let l:=lookupWeight r.edges r.values
 (∀x y,D x y→1≤l x y∧l x y≤maxInput w r.edges)∧
 (∀x y,D x y→l x y=l y x)∧Consistent D (fun x y=>(l x y:K))∧
 editCost w (fun x y=>(l x y:K)) r.edges=r.budget∧IncOK io w (fun x y=>(l x y:K)) r.edges∧
 (∀b:Nat,WalkRepair (K:=K) io w D r.edges b↔r.budget≤b)
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem empty_result_correct (w:V→V→Nat)(D:V→V→Prop)(io:Bool)(hEmpty:∀x y,¬D x y):
 ResultCorrect (K:=K) w D io ⟨.leaf 0,[],0,[]⟩:=by
 refine ⟨?_,rfl,Nat.le_refl _,?_,?_,?_,rfl,?_,?_⟩
 · refine ⟨?_,by simp⟩
   intro x y;constructor
   · intro he;exact False.elim (hEmpty x y he.1)
   · intro he;obtain ⟨e,he,_⟩:=he;contradiction
 · intro x y he;exact False.elim (hEmpty x y he)
 · intro x y he;exact False.elim (hEmpty x y he)
 · intro x y he;exact False.elim (hEmpty x y he)
 · intro hi e he;contradiction
 · intro b
   constructor
   · intro _;change 0≤b;omega
   · intro _
     refine ⟨fun _ _=>0,?_,?_,?_,by simp[editCost],?_⟩
     · intro x y he;exact False.elim (hEmpty x y he)
     · intro x y he;exact False.elim (hEmpty x y he)
     · intro x y he;exact False.elim (hEmpty x y he)
     · intro hi e he;contradiction
theorem executable_repair_correct {L:List (List V)}(h:Ordered L)(adj:V→V→Bool)(w:V→V→Nat)(io:Bool)
 (D:V→V→Prop)(hAdj:∀x y,adj x y=true↔D x y)(hD:SubE D (Edges L))
 (hSym:∀x y,D x y→D y x)(hPos:∀x y,D x y→0<w x y):
 ∃r,repairBags L adj w io=some r∧ResultCorrect (K:=K) w D io r∧
 ∀C,((List.range (C+1)).map (fun c=>(GilbertQ3.read (table io r.p C) c).length)).sum≤planLeaves r.p*(C+1):=by
 obtain ⟨s,hs,hOK,hV,hE⟩:=compile_bags_correct h
 have hSub:SubE D (stateE s):=fun x y hd=>hE x y (hD x y hd)
 have hU:∀x,stateV s x→x∈L.flatten:=by
   intro x hx
   rw[hV] at hx
   obtain ⟨B,hB,hx⟩:=hx
   exact List.mem_flatten.mpr ⟨B,hB,hx⟩
 cases s with
 |empty=>
   let r:RepairResult V:=⟨.leaf 0,[],0,[]⟩
   refine ⟨r,by simp[repairBags,hs,r],empty_result_correct w D io (fun x y hd=>hSub x y hd),?_⟩
   intro C
   change _≤planLeaves (.leaf 0)*(C+1)
   rw[leaves_eq]
   exact GilbertIntervalConnection.literal_record_bound io (.leaf 0) C (0:K)
 |single x=>
   let r:RepairResult V:=⟨.leaf 0,[],0,[]⟩
   refine ⟨r,by simp[repairBags,hs,r],empty_result_correct w D io (fun x y hd=>hSub x y hd),?_⟩
   intro C
   change _≤planLeaves (.leaf 0)*(C+1)
   rw[leaves_eq]
   exact GilbertIntervalConnection.literal_record_bound io (.leaf 0) C (0:K)
 |full t=>
   let p:=toPlan adj w t
   let E:=toEdges adj t
   obtain ⟨hP,hList,hEval,hTrace⟩:=compile_tree_correct (K:=K) t hOK adj w D hAdj hSym hPos
   obtain ⟨hL,hRes⟩:=reconstruct_given (K:=K) (ok_net t hOK) hSub w hSym hPos L.flatten hU p E hList hEval hTrace
   obtain ⟨c,ns,hRep,hLen,hBound,hPos',hSym',hCon,hCost,hInc,hMin⟩:=hRes io
   let r:RepairResult V:=⟨p,E,c,ns⟩
   refine ⟨r,?_,⟨hL,hLen,hBound,hPos',hSym',hCon,hCost,hInc,hMin⟩,?_⟩
   · unfold repairBags
     simp[hs,r,p,E,hRep]
   · intro C
     change _≤planLeaves p*(C+1)
     rw[leaves_eq]
     exact GilbertIntervalConnection.literal_record_bound io p C (0:K)
end GilbertExecutableRepair
#print axioms GilbertExecutableRepair.executable_repair_correct
