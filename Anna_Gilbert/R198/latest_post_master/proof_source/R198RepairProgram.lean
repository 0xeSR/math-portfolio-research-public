import R198OutputProgram
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198RepairProgram
open Lean.Grind R198PrimitiveProgram R198BinProgram R198ListProgram R198RowProgram R198BitOps R198BinaryRefinement
open R198CacheProgram R198RecoverProgram R198OutputProgram R198NumericEnvelope
open GilbertQ3 GilbertOptimalRepair GilbertDPBacktrack GilbertDPSize GilbertCachedDP GilbertPlanMetric GilbertTraceGraph GilbertReturnedRepair GilbertCachedRepair
open R198CacheMeter R198RootMeter R198RecoveryMeter R198ListMeter R198OutputMeter R198TraceBits
variable {V:Type}
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
def repairP (w:V→V→Nat)(E:EList V)(io:Bool)(p:Plan):Program (Option (Nat×List Nat)):=do
 let C←lengthP E
 let T←cacheP io C p
 let sc←firstP (rows T)
 match sc with
 |none=>pure none
 |some c=>do
   let R←readP (rows T) c
   match R.head? with
   |none=>pure none
   |some i=>do
     let bt←recoverP io T c i.lo
     match bt with
     |none=>pure none
     |some tr=>do
       let out←outputP p tr
       let M←maxP w E
       let cl←clampP M out
       pure (some (c,cl))
theorem repairP_result (w:V→V→Nat)(E:EList V)(io:Bool)(p:Plan):
 result (repairP w E io p)=repairValuesCached w E io p:=by
 unfold repairP repairValuesCached
 simp only[result_do,lengthP_result,cacheP_result,firstP_result]
 cases hs:firstNonempty (rows (cache io E.length p)) with
 |none=>rfl
 |some c=>
   simp only[result_do,readP_result]
   cases hr:(GilbertQ3.read (rows (cache io E.length p)) c).head? with
   |none=>simp[hr,result_pure]
   |some i=>
     simp only[result_do,recoverP_result]
     cases he:recoverCached io (cache io E.length p) c i.lo <;>
       simp [hr,he,result_pure,result_do,outputP_result,maxP_result,clampP_result]
theorem repairP_count (w:V→V→Nat)(E:EList V)(io:Bool)(p:Plan):
 (trace (repairP w E io p)).length≤5*(meterRepairValuesCached w E io p).2:=by
 let C:=E.length
 let T:=cache io C p
 have hCache:=cacheP_count io C p
 have hScan:=firstP_count (rows T)
 simp only[repairP,trace_do,lengthP_count,lengthP_result,cacheP_result,firstP_result,List.length_append,meterRepairValuesCached,meteredCache_exact,meterFirst_exact]
 cases hs:firstNonempty (rows T) with
 |none=>
   simp only[trace_pure,List.length_nil]
   dsimp [C,T] at hCache hScan
   omega
 |some c=>
   have hRead:=readP_count (rows T) c
   simp only[trace_do,readP_result,List.length_append,meteredRead_exact]
   cases hr:(GilbertQ3.read (rows T) c).head? with
   |none=>simp only[trace_pure,List.length_nil];dsimp [C,T] at hCache hScan hRead;omega
   |some i=>
     have hRec:=recoverP_count io T c i.lo
     simp only[trace_do,recoverP_result,List.length_append,meteredRecover_exact]
     cases ht:recoverCached io T c i.lo with
     |none=>simp only[trace_pure,List.length_nil];dsimp [C,T] at hCache hScan hRead hRec;omega
     |some tr=>
       have hOut:=outputP_count p tr
       have hMax:=maxP_count w E
       have hClamp:=clampP_count (maxInput w E) (outputValues p tr)
       simp only[trace_do,outputP_result,maxP_result,trace_pure,List.append_nil,List.length_append,meterOutput_exact,(meterMax_exact _ _).1]
       dsimp [C,T] at hCache hScan hRead hRec
       omega
theorem repairP_safe (_field:K)(D:Nat)(w:V→V→Nat)(E:EList V)(io:Bool)(p:Plan)(hW:weightSum p≤D)
 (hC:E.length+1≤D)(hInp:∀e∈E,w e.1 e.2≤D):
 Safe (2*D) (repairP w E io p):=by
 unfold repairP
 apply safe_do _ _ _ (safe_mono D (2*D) _ (lengthP_safe D E (by omega) (by omega)) (by omega))
 rw[lengthP_result]
 apply safe_do _ _ _ (safe_mono D (2*D) _ (cacheP_safe D io E.length p hC hW) (by omega))
 rw[cacheP_result]
 let T:=cache io E.length p
 have hLen:(rows T).length=E.length+1:=by rw[cache_rows,table_length]
 apply safe_do _ _ _ (safe_mono D (2*D) _ (firstP_safe D (rows T) (by omega) (by omega)) (by omega))
 rw[firstP_result]
 cases hs:firstNonempty (rows T) with
 |none=>exact safe_pure _ _
 |some c=>
   have hc':=nonempty_index ((scan_some (rows T) c).mp hs).1
   have hc:c≤E.length:=by omega
   apply safe_do _ _ _ (safe_mono D (2*D) _ (readP_safe D (rows T) c (by omega) (by omega)) (by omega))
   rw[readP_result]
   cases hr:(GilbertQ3.read (rows T) c).head? with
   |none=>exact safe_pure _ _
   |some i=>
     have hi:i∈GilbertQ3.read (rows T) c:=List.mem_of_head? hr
     have hI:=bounded_cached io p E.length c hc i hi
     have hx:i.lo≤D:=Nat.le_trans hI.1 hW
     apply safe_do _ _ _ (recoverP_safe D io p E.length c i.lo hc hC hx hW)
     rw[recoverP_result]
     cases he:recoverCached io T c i.lo with
     |none=>exact safe_pure _ _
     |some tr=>
       have hTrace:=recover_trace_safe (0:K) io p E.length c i.lo D hc hx hW tr he
       apply safe_do _ _ _ (safe_mono D (2*D) _ (outputP_safe D p tr hW) (by omega))
       rw[outputP_result]
       apply safe_do _ _ _ (safe_mono D (2*D) _ (maxP_safe D w E hInp (by omega)) (by omega))
       rw[maxP_result]
       apply safe_do _ _ _ (safe_mono D (2*D) _ (clampP_safe D _ _ (maxInput_le_of D w E hInp (by omega)) (by omega) (output_values_safe D E.length p tr hTrace)) (by omega))
       exact safe_pure _ _
theorem repairP_width (_field:K)(B:Nat)(w:V→V→Nat)(E:EList V)(io:Bool)(p:Plan)(hW:AllWeightsLe (2^B) p)
 (hInp:∀e∈E,w e.1 e.2≤2^B):
 ∀z∈trace (repairP w E io p),z.a<2^wordWidth B p E.length∧z.b<2^wordWidth B p E.length:=by
 let D:=numericEnvelope B p E.length
 have h1:weightSum p≤D:=Nat.le_max_left _ _
 have h2:E.length+1≤D:=Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
 have h3:2^B≤D:=Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
 have hSafe:=repairP_safe (0:K) D w E io p h1 h2 (fun e he=>Nat.le_trans (hInp e he) h3)
 exact safe_word (2*D) _ _ hSafe (envelope_power B p E.length hW)
theorem repairP_binary (_field:K)(B:Nat)(w:V→V→Nat)(E:EList V)(io:Bool)(p:Plan)(hW:AllWeightsLe (2^B) p)
 (hInp:∀e∈E,w e.1 e.2≤2^B):
 let k:=wordWidth B p E.length
 (bitExec k (repairP w E io p)).1=repairValuesCached w E io p∧
 (bitExec k (repairP w E io p)).2≤5*(meterRepairValuesCached w E io p).2*(16*k+6):=by
 have h:=program_bit_bound (wordWidth B p E.length) (repairP w E io p) (repairP_width (0:K) B w E io p hW hInp)
 rw[repairP_result] at h
 exact ⟨h.1,Nat.le_trans h.2 (Nat.mul_le_mul_right _ (repairP_count w E io p))⟩
#print axioms repairP_result
#print axioms repairP_count
#print axioms repairP_safe
#print axioms repairP_width
#print axioms repairP_binary
end R198RepairProgram
