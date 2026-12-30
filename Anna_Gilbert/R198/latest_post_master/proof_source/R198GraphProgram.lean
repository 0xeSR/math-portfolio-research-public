import R198RepairProgram
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198GraphProgram
open Lean.Grind R198PrimitiveProgram R198BinaryRefinement R198RepairProgram R198NumericEnvelope
open GilbertQ3 GilbertDPSize GilbertTreeCompiler GilbertBagCompiler GilbertTreeToPlan GilbertExecutableRepair GilbertCachedRepair GilbertWidthCompletion GilbertBagElimination
open R198GraphMeter R198Polynomial R198CompilerSize R198BagMeter R198TreeOutputMeter R198RootMeter
variable {V:Type}[DecidableEq V]
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
def graphP (L:List (List V))(adj:V→V→Bool)(w:V→V→Nat)(io:Bool):Program (Option (RepairResult V)):=
 match compileBags L with
 |none=>pure none
 |some .empty |some (.single _)=>pure (some ⟨.leaf 0,[],0,[]⟩)
 |some (.full t)=>do
   let p:=toPlan adj w t
   let E:=toEdges adj t
   let r←repairP w E io p
   pure (r.map (fun q=>⟨p,E,q.1,q.2⟩))
theorem graphP_result (L:List (List V))(adj:V→V→Bool)(w:V→V→Nat)(io:Bool):
 result (graphP L adj w io)=repairBagsCached L adj w io:=by
 unfold graphP repairBagsCached
 cases hs:compileBags L with
 |none=>rfl
 |some s=>
   cases s with
   |empty=>rfl
   |single x=>rfl
   |full t=>
     simp only[result_do,repairP_result,result_pure]
     cases hr:repairValuesCached w (toEdges adj t) io (toPlan adj w t) <;> simp[hr]
theorem graphP_count (L:List (List V))(adj:V→V→Bool)(w:V→V→Nat)(io:Bool):
 (trace (graphP L adj w io)).length≤5*(meterRepairBags L adj w io).2:=by
 unfold graphP meterRepairBags
 dsimp only
 rw[meterCompile_exact]
 cases hs:compileBags L with
 |none=>simp[trace_pure]
 |some s=>
   cases s with
   |empty=>simp[trace_pure]
   |single x=>simp[trace_pure]
   |full t=>
     have h:=repairP_count w (toEdges adj t) io (toPlan adj w t)
     simp only[trace_do,trace_pure,List.append_nil,meterPlan_exact,meterEdges_exact]
     omega
theorem toEdges_adj (adj:V→V→Bool){u v:V}(t:Tree V u v)(e:V×V)(he:e∈toEdges adj t):adj e.1 e.2=true:=by
 induction t with
 |tip a b=>
   unfold toEdges at he
   split at he
   next h=>
     have he':e=(a,b):=by simpa using he
     subst e
     exact h
   next=>contradiction
 |par l r ih iq|ser l r ih iq=>
   rw[toEdges] at he
   rcases List.mem_append.mp he with hl|hr
   · exact ih hl
   · exact iq hr
def graphWidth (B:Nat)(L:List (List V)):Nat:=B+12*L.length+3
theorem graphP_width (_field:K)(B:Nat)(L:List (List V))(adj:V→V→Bool)(w:V→V→Nat)(io:Bool)
 (hSize:∀b∈L,b.length≤3)(hW:∀x y,adj x y=true→w x y≤2^B):
 ∀z∈trace (graphP L adj w io),z.a<2^graphWidth B L∧z.b<2^graphWidth B L:=by
 unfold graphP
 cases hs:compileBags L with
 |none=>intro z hz;rw[trace_pure] at hz;contradiction
 |some s=>
   cases s with
   |empty=>intro z hz;rw[trace_pure] at hz;contradiction
   |single x=>intro z hz;rw[trace_pure] at hz;contradiction
   |full t=>
     let p:=toPlan adj w t
     let E:=toEdges adj t
     have hRes:=compiled_expression_resource_bound L adj w t hs hSize
     change GilbertIntervalConnection.leaves p≤6*L.length∧E.length≤GilbertIntervalConnection.leaves p at hRes
     have hAdj:∀e∈E,adj e.1 e.2=true:=fun e he=>toEdges_adj adj t e he
     have hInp:∀e∈E,w e.1 e.2≤2^B:=fun e he=>hW e.1 e.2 (hAdj e he)
     have hp:AllWeightsLe (2^B) p:=toPlan_weights adj w t _ hInp
     have hk:wordWidth B p E.length≤graphWidth B L:=by unfold wordWidth graphWidth;omega
     intro z hz
     simp only[trace_do,trace_pure,List.append_nil] at hz
     have h:=repairP_width (0:K) B w E io p hp hInp z hz
     have hpow:=Nat.pow_le_pow_right (show 0<2 by decide) hk
     exact ⟨Nat.lt_of_lt_of_le h.1 hpow,Nat.lt_of_lt_of_le h.2 hpow⟩
theorem graph_binary (_field:K)(B:Nat)(L:List (List V))(adj:V→V→Bool)(w:V→V→Nat)(io:Bool)
 (hSize:∀b∈L,b.length≤3)(hW:∀x y,adj x y=true→w x y≤2^B):
 let k:=graphWidth B L
 (bitExec k (graphP L adj w io)).1=repairBags L adj w io∧
 (bitExec k (graphP L adj w io)).2≤5*graphUpper L.length (6*L.length) (6*L.length)*(16*k+6):=by
 have h:=program_bit_bound (graphWidth B L) (graphP L adj w io) (graphP_width (0:K) B L adj w io hSize hW)
 rw[graphP_result,cached_bags_exact] at h
 have hc:=graphP_count L adj w io
 have hm:=graph_direct_polynomial (0:K) L adj w io hSize
 exact ⟨h.1,Nat.le_trans h.2 (Nat.mul_le_mul_right _ (Nat.le_trans hc (Nat.mul_le_mul_left 5 hm)))⟩
def structuralAndBitCost (B:Nat)(L:List (List V))(adj:V→V→Bool)(w:V→V→Nat)(io:Bool):Nat:=
 (meterRepairBags L adj w io).2+(bitExec (graphWidth B L) (graphP L adj w io)).2
theorem graph_total_bound (_field:K)(B:Nat)(L:List (List V))(adj:V→V→Bool)(w:V→V→Nat)(io:Bool)
 (hSize:∀b∈L,b.length≤3)(hW:∀x y,adj x y=true→w x y≤2^B):
 structuralAndBitCost B L adj w io≤graphUpper L.length (6*L.length) (6*L.length)*(1+5*(16*graphWidth B L+6)):=by
 have h:=graph_binary (0:K) B L adj w io hSize hW
 have hm:=graph_direct_polynomial (0:K) L adj w io hSize
 unfold structuralAndBitCost
 have he:graphUpper L.length (6*L.length) (6*L.length)*(1+5*(16*graphWidth B L+6))=
   graphUpper L.length (6*L.length) (6*L.length)+5*graphUpper L.length (6*L.length) (6*L.length)*(16*graphWidth B L+6):=by
   rw[Nat.mul_add,Nat.mul_one]
   ac_rfl
 rw[he]
 exact Nat.add_le_add hm h.2
theorem graph_binary_optimal (B:Nat){L:List (List V)}(hOrd:Ordered L)(adj:V→V→Bool)(w:V→V→Nat)(io:Bool)
 (D:V→V→Prop)(hAdj:∀x y,adj x y=true↔D x y)(hD:SubE D (Edges L))
 (hSym:∀x y,D x y→D y x)(hPos:∀x y,D x y→0<w x y)
 (hSize:∀b∈L,b.length≤3)(hW:∀x y,adj x y=true→w x y≤2^B):
 ∃r,(bitExec (graphWidth B L) (graphP L adj w io)).1=some r∧ResultCorrect (K:=K) w D io r∧
 structuralAndBitCost B L adj w io≤graphUpper L.length (6*L.length) (6*L.length)*(1+5*(16*graphWidth B L+6)):=by
 obtain ⟨r,hr,hCorrect,hStore⟩:=executable_repair_correct (K:=K) hOrd adj w io D hAdj hD hSym hPos
 have hBin:=graph_binary (0:K) B L adj w io hSize hW
 exact ⟨r,hBin.1.trans hr,hCorrect,graph_total_bound (0:K) B L adj w io hSize hW⟩
#print axioms graphP_result
#print axioms graphP_count
#print axioms toEdges_adj
#print axioms graphP_width
#print axioms graph_binary
#print axioms graph_total_bound
#print axioms graph_binary_optimal
end R198GraphProgram
