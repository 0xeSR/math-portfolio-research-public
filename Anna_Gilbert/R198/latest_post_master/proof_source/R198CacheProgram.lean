import R198RowProgram
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198CacheProgram
open Lean.Grind R198PrimitiveProgram R198BinProgram R198ListProgram R198RowProgram R198BitOps R198BinaryRefinement R198NumericEnvelope
open GilbertQ3 GilbertDPSize GilbertCachedDP GilbertDPWork R198ListMeter R198CacheMeter
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
def rowP (ser:Bool)(L R:List (List Bin))(c:Nat):Program (List Bin):=do
 let A←rawP ser L R c
 tidyP A
theorem rowP_result (ser:Bool)(L R:List (List Bin))(c:Nat):result (rowP ser L R c)=tidy (raw ser L R c):=by
 simp[rowP,result_do,rawP_result,tidyP_result]
theorem rowP_safe (D:Nat)(io ser:Bool)(p q:Plan)(C c:Nat)(hc:c≤C)(hC:C+1≤D)(hW:weightSum p+weightSum q≤D):
 Safe D (rowP ser (rows (cache io C p)) (rows (cache io C q)) c):=by
 unfold rowP
 apply safe_do D _ _ (rawP_safe D C ser _ _ c hc hC
   (fun a ha=>row_mono _ _ _ (bounded_cached io p C a ha) (by omega))
   (fun a ha=>row_mono _ _ _ (bounded_cached io q C a ha) (by omega)))
 rw[rawP_result]
 exact tidyP_safe D _ (row_mono _ _ _ (actual_raw_bounded io ser p q C c hc) hW)
theorem rowP_count (ser:Bool)(L R:List (List Bin))(c:Nat):
 (trace (rowP ser L R c)).length≤5*((meterRaw ser L R c).2+(meteredTidy (raw ser L R c)).2):=by
 have h1:=rawP_count ser L R c
 have h2:=tidyP_count (raw ser L R c)
 simp only[rowP,trace_do,rawP_result,List.length_append]
 omega
def rowsAuxP (ser:Bool)(L R:List (List Bin))(cs:List Nat):Program (List (List Bin)):=mapP (rowP ser L R) cs
theorem rowsAuxP_result (ser:Bool)(L R:List (List Bin))(cs:List Nat):
 result (rowsAuxP ser L R cs)=cs.map (fun c=>tidy (raw ser L R c)):=by simp[rowsAuxP,mapP_result,rowP_result]
theorem rowsAuxP_count (ser:Bool)(L R:List (List Bin))(cs:List Nat):
 (trace (rowsAuxP ser L R cs)).length≤5*(meterRowsAux ser L R cs).2:=by
 induction cs with
 |nil=>simp[rowsAuxP,mapP,trace_pure,meterRowsAux]
 |cons c cs ih=>
   have h:=rowP_count ser L R c
   change (trace (mapP (rowP ser L R) cs)).length≤_ at ih
   change (trace (mapP (rowP ser L R) (c::cs))).length≤_
   simp only[mapP,trace_do,trace_pure,List.append_nil,List.length_append,meterRowsAux,meterRaw_exact]
   omega
def rowsP (ser:Bool)(L R:List (List Bin))(C:Nat):Program (List (List Bin)):=do
 let cs←budgetsP C
 rowsAuxP ser L R cs
theorem rowsP_result (ser:Bool)(L R:List (List Bin))(C:Nat):
 result (rowsP ser L R C)=(List.range (C+1)).map (fun c=>tidy (raw ser L R c)):=by
 simp[rowsP,result_do,budgets_result,rowsAuxP_result]
theorem rowsP_safe (D:Nat)(io ser:Bool)(p q:Plan)(C:Nat)(hC:C+1≤D)(hW:weightSum p+weightSum q≤D):
 Safe D (rowsP ser (rows (cache io C p)) (rows (cache io C q)) C):=by
 unfold rowsP
 apply safe_do D _ _ (budgets_safe D C hC)
 rw[budgets_result]
 unfold rowsAuxP
 apply mapP_safe
 intro c hc
 exact rowP_safe D io ser p q C c (by have h:=List.mem_range.mp hc;omega) hC hW
theorem rowsP_count (ser:Bool)(L R:List (List Bin))(C:Nat):
 (trace (rowsP ser L R C)).length≤5*(meterRows ser L R C).2:=by
 have h:=rowsAuxP_count ser L R (List.range (C+1))
 simp only[rowsP,trace_do,budgets_count,budgets_result,List.length_append,meterRows]
 omega
def leafRowP (io:Bool)(w c:Nat):Program (List Bin):=do
 let i←leafP io w c
 pure [i]
def leafRowsP (io:Bool)(w C:Nat):Program (List (List Bin)):=do
 let cs←budgetsP C
 mapP (leafRowP io w) cs
theorem leafRowsP_result (io:Bool)(w C:Nat):
 result (leafRowsP io w C)=(List.range (C+1)).map (fun c=>[leafBin io w c]):=by
 simp[leafRowsP,result_do,budgets_result,mapP_result,leafRowP,leaf_exact,result_pure]
theorem leafRowsP_safe (D:Nat)(io:Bool)(w C:Nat)(hw:w≤D)(hc:C+1≤D):Safe D (leafRowsP io w C):=by
 unfold leafRowsP
 apply safe_do D _ _ (budgets_safe D C hc)
 rw[budgets_result]
 apply mapP_safe
 intro c h
 unfold leafRowP
 apply safe_do D _ _ (leaf_safe D io w c hw (by have hh:=List.mem_range.mp h;omega))
 exact safe_pure D _
theorem leafRowsP_count (io:Bool)(w C:Nat):
 (trace (leafRowsP io w C)).length≤5*(meterLeaf io w C).2:=by
 have h:=mapP_count (leafRowP io w) (List.range (C+1)) 2 (by intro c hc;simp[leafRowP,trace_do,leaf_trace,trace_pure])
 rw[List.length_range] at h
 simp only[leafRowsP,trace_do,budgets_count,budgets_result,List.length_append,(meterLeaf_exact io w C).2]
 omega
def cacheP (io:Bool)(C:Nat):(p:Plan)→Program (Cache p)
 |.leaf w=>do
   let R←leafRowsP io w C
   pure (.leaf w R)
 |.par p q=>do
   let l←cacheP io C p
   let r←cacheP io C q
   let R←rowsP false (rows l) (rows r) C
   pure (.par l r R)
 |.ser p q=>do
   let l←cacheP io C p
   let r←cacheP io C q
   let R←rowsP true (rows l) (rows r) C
   pure (.ser l r R)
theorem cacheP_result (io:Bool)(C:Nat)(p:Plan):result (cacheP io C p)=cache io C p:=by
 induction p with
 |leaf w=>simp[cacheP,result_do,result_pure,leafRowsP_result,cache]
 |par p q ih iq=>simp[cacheP,result_do,result_pure,ih,iq,rowsP_result,cache]
 |ser p q ih iq=>simp[cacheP,result_do,result_pure,ih,iq,rowsP_result,cache]
theorem cacheP_safe (D:Nat)(io:Bool)(C:Nat)(p:Plan)(hC:C+1≤D)(hW:weightSum p≤D):Safe D (cacheP io C p):=by
 induction p with
 |leaf w=>
   unfold cacheP
   apply safe_do D _ _ (leafRowsP_safe D io w C hW hC)
   exact safe_pure D _
 |par p q ih iq=>
   change weightSum p+weightSum q≤D at hW
   unfold cacheP
   apply safe_do D _ _ (ih (by omega))
   rw[cacheP_result]
   apply safe_do D _ _ (iq (by omega))
   rw[cacheP_result]
   apply safe_do D _ _ (rowsP_safe D io false p q C hC hW)
   exact safe_pure D _
 |ser p q ih iq=>
   change weightSum p+weightSum q≤D at hW
   unfold cacheP
   apply safe_do D _ _ (ih (by omega))
   rw[cacheP_result]
   apply safe_do D _ _ (iq (by omega))
   rw[cacheP_result]
   apply safe_do D _ _ (rowsP_safe D io true p q C hC hW)
   exact safe_pure D _
theorem cacheP_count (io:Bool)(C:Nat)(p:Plan):
 (trace (cacheP io C p)).length≤5*(meteredCache io C p).2:=by
 induction p with
 |leaf w=>
   have h:=leafRowsP_count io w C
   simp only[cacheP,trace_do,trace_pure,List.append_nil,meteredCache]
   omega
 |par p q ih iq=>
   have h:=rowsP_count false (rows (cache io C p)) (rows (cache io C q)) C
   simp only[cacheP,trace_do,cacheP_result,trace_pure,List.append_nil,List.length_append,meteredCache,meteredCache_exact]
   omega
 |ser p q ih iq=>
   have h:=rowsP_count true (rows (cache io C p)) (rows (cache io C q)) C
   simp only[cacheP,trace_do,cacheP_result,trace_pure,List.append_nil,List.length_append,meteredCache,meteredCache_exact]
   omega
theorem cacheP_binary (B:Nat)(io:Bool)(p:Plan)(C:Nat)(h:AllWeightsLe (2^B) p):
 let k:=wordWidth B p C
 (bitExec k (cacheP io C p)).1=cache io C p ∧
 (bitExec k (cacheP io C p)).2≤5*(meteredCache io C p).2*(16*k+6):=by
 let D:=numericEnvelope B p C
 have hW:weightSum p≤D:=Nat.le_max_left _ _
 have hC:C+1≤D:=Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
 have hD:D<2^wordWidth B p C:=by have hE:=envelope_power B p C h;omega
 have hSafe:=cacheP_safe D io C p hC hW
 have hBin:=program_bit_bound (wordWidth B p C) (cacheP io C p) (safe_word D _ _ hSafe hD)
 rw[cacheP_result] at hBin
 exact ⟨hBin.1,Nat.le_trans hBin.2 (Nat.mul_le_mul_right _ (cacheP_count io C p))⟩
theorem cacheP_polynomial (_field:K)(B:Nat)(io:Bool)(p:Plan)(C:Nat)(h:AllWeightsLe (2^B) p):
 let k:=wordWidth B p C
 (bitExec k (cacheP io C p)).1=cache io C p ∧
 (bitExec k (cacheP io C p)).2≤5*((2*GilbertIntervalConnection.leaves p-1)*(R198CacheMeter.nodeUpper (GilbertIntervalConnection.leaves p) C+1))*(16*k+6):=by
 have hh:=cacheP_binary B io p C h
 have hm:=meteredCache_bound (0:K) io C (GilbertIntervalConnection.leaves p) p (Nat.le_refl _)
 exact ⟨hh.1,Nat.le_trans hh.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hm))⟩
#print axioms rowP_result
#print axioms rowP_safe
#print axioms rowP_count
#print axioms rowsAuxP_result
#print axioms rowsAuxP_count
#print axioms rowsP_result
#print axioms rowsP_safe
#print axioms rowsP_count
#print axioms leafRowsP_result
#print axioms leafRowsP_safe
#print axioms leafRowsP_count
#print axioms cacheP_result
#print axioms cacheP_safe
#print axioms cacheP_count
#print axioms cacheP_binary
#print axioms cacheP_polynomial
end R198CacheProgram
