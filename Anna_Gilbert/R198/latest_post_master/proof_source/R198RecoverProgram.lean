import R198ChoiceProgram
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198RecoverProgram
open Lean.Grind R198PrimitiveProgram R198BinProgram R198ListProgram R198RowProgram R198BitOps R198BinaryRefinement R198RecoveryPrimitives R198CandidateProgram R198ChoiceProgram
open GilbertQ3 GilbertDPBacktrack GilbertDPSize GilbertCachedDP R198ScanMeter R198ListMeter R198RecoveryMeter R198TraceBits
def recoverP (io:Bool){p:Plan}:Cache p→Nat→Nat→Program (Option Trace)
 |.leaf w _,c,x=>do
   let i←leafP io w c
   let h←membershipP i x
   pure (if h then some (.leaf x) else none)
 |.par l r _,c,x=>do
   let a←nodeSelectP false (rows l) (rows r) c x
   match a with
   |none=>pure none
   |some s=>do
     let b←call .sub c s.1
     let tl←recoverP io l s.1 s.2.1
     let tr←recoverP io r b s.2.2
     pure (do let t←tl;let u←tr;pure (.par s.1 t u))
 |.ser l r _,c,x=>do
   let a←nodeSelectP true (rows l) (rows r) c x
   match a with
   |none=>pure none
   |some s=>do
     let b←call .sub c s.1
     let tl←recoverP io l s.1 s.2.1
     let tr←recoverP io r b s.2.2
     pure (do let t←tl;let u←tr;pure (.ser s.1 s.2.1 s.2.2 t u))
theorem recoverP_result (io:Bool){p:Plan}(T:Cache p)(c x:Nat):result (recoverP io T c x)=recoverCached io T c x:=by
 induction T generalizing c x with
 |leaf w R=>simp[recoverP,result_do,leaf_exact,membership_result,result_pure,recoverCached]
 |par l r R ih iq=>
   simp only[recoverP,result_do,nodeSelectP_result,candidateList,Bool.false_eq_true,if_false,recoverCached]
   cases h:select (parallelCandidates c x) (cacheChoice (rows l) (rows r) c x false) with
   |none=>rfl
   |some s=>simp[result_do,result_call,meaning,ih,iq,result_pure]
 |ser l r R ih iq=>
   simp only[recoverP,result_do,nodeSelectP_result,candidateList,if_true,recoverCached]
   cases h:select (seriesCacheCandidates (rows l) (rows r) c x) (cacheChoice (rows l) (rows r) c x true) with
   |none=>rfl
   |some s=>simp[result_do,result_call,meaning,ih,iq,result_pure]
theorem recoverP_count (io:Bool){p:Plan}(T:Cache p)(c x:Nat):
 (trace (recoverP io T c x)).length≤5*(meteredRecover io T c x).2:=by
 induction T generalizing c x with
 |leaf w R=>
   simp [recoverP,trace_do,leaf_exact,leaf_trace,membership_trace,trace_pure,meteredRecover]
 |par l r R ih iq=>
   let a:=nodeSelectP false (rows l) (rows r) c x
   let m:=meterNodeSelect false (rows l) (rows r) c x
   have hA:result a=m.1:=by rw[nodeSelectP_result,meterNodeSelect_exact]
   have hC:(trace a).length≤5*m.2:=nodeSelectP_count false (rows l) (rows r) c x
   change (trace (a >>= fun s=>match s with
      |none=>pure none
      |some z=>do let b←call .sub c z.1;let tl←recoverP io l z.1 z.2.1;let tr←recoverP io r b z.2.2;pure (do let t←tl;let u←tr;pure (Trace.par z.1 t u)))).length≤_
   rw[trace_do,hA]
   unfold meteredRecover
   change _≤5*(match m.1 with
    |none=>(none,m.2+1)
    |some z=>let t:=meteredRecover io l z.1 z.2.1
             let u:=meteredRecover io r (c-z.1) z.2.2
             ((do let tl←t.1;let tr←u.1;pure (Trace.par z.1 tl tr)),m.2+t.2+u.2+1)).2
   cases hs:m.1 with
   |none=>
     simp only[trace_pure,List.append_nil]
     change (trace a).length≤5*(m.2+1)
     exact Nat.le_trans hC (by omega)
   |some z=>
     have hL:=ih z.1 z.2.1
     have hR:=iq (c-z.1) z.2.2
     simp only[trace_do,trace_call,result_call,meaning,trace_pure,List.append_nil,List.length_append,List.length_cons,List.length_nil]
     omega
 |ser l r R ih iq=>
   let a:=nodeSelectP true (rows l) (rows r) c x
   let m:=meterNodeSelect true (rows l) (rows r) c x
   have hA:result a=m.1:=by rw[nodeSelectP_result,meterNodeSelect_exact]
   have hC:(trace a).length≤5*m.2:=nodeSelectP_count true (rows l) (rows r) c x
   change (trace (a >>= fun s=>match s with
      |none=>pure none
      |some z=>do let b←call .sub c z.1;let tl←recoverP io l z.1 z.2.1;let tr←recoverP io r b z.2.2;pure (do let t←tl;let u←tr;pure (Trace.ser z.1 z.2.1 z.2.2 t u)))).length≤_
   rw[trace_do,hA]
   unfold meteredRecover
   change _≤5*(match m.1 with
    |none=>(none,m.2+1)
    |some z=>let t:=meteredRecover io l z.1 z.2.1
             let u:=meteredRecover io r (c-z.1) z.2.2
             ((do let tl←t.1;let tr←u.1;pure (Trace.ser z.1 z.2.1 z.2.2 tl tr)),m.2+t.2+u.2+1)).2
   cases hs:m.1 with
   |none=>
     simp only[trace_pure,List.append_nil]
     change (trace a).length≤5*(m.2+1)
     exact Nat.le_trans hC (by omega)
   |some z=>
     have hL:=ih z.1 z.2.1
     have hR:=iq (c-z.1) z.2.2
     simp only[trace_do,trace_call,result_call,meaning,trace_pure,List.append_nil,List.length_append,List.length_cons,List.length_nil]
     omega
theorem recoverP_safe (D:Nat)(io:Bool)(p:Plan)(C c x:Nat)(hc:c≤C)(hC:C+1≤D)(hx:x≤D)(hW:weightSum p≤D):
 Safe (2*D) (recoverP io (cache io C p) c x):=by
 induction p generalizing c x with
 |leaf w=>
   change w≤D at hW
   simp only[cache,recoverP]
   apply safe_do _ _ _ (safe_mono D (2*D) _ (leaf_safe D io w c hW (by omega)) (by omega))
   rw[leaf_exact]
   apply safe_do _ _ _ (safe_mono D (2*D) _ (membership_safe D _ x (bounded_mono w D _ (bounded_leaf io w c) hW) hx) (by omega))
   exact safe_pure _ _
 |par p q ih iq=>
   change weightSum p+weightSum q≤D at hW
   simp only[cache,recoverP]
   apply safe_do _ _ _ (nodeSelectP_safe D io false p q C c x hc hC hx (by omega) (by omega))
   cases he:result (nodeSelectP false (rows (cache io C p)) (rows (cache io C q)) c x) with
   |none=>exact safe_pure _ _
   |some s=>
     have hs:=selected_actual_bound D io false p q C c x hc (by omega) (by omega) hx s he
     apply safe_do _ _ _ (safe_call _ .sub c s.1 (by omega) (by omega))
     rw[result_call]
     apply safe_do _ _ _ (ih s.1 s.2.1 (by omega) hs.2.1 (by omega))
     apply safe_do _ _ _ (iq (c-s.1) s.2.2 (by omega) hs.2.2 (by omega))
     exact safe_pure _ _
 |ser p q ih iq=>
   change weightSum p+weightSum q≤D at hW
   simp only[cache,recoverP]
   apply safe_do _ _ _ (nodeSelectP_safe D io true p q C c x hc hC hx (by omega) (by omega))
   cases he:result (nodeSelectP true (rows (cache io C p)) (rows (cache io C q)) c x) with
   |none=>exact safe_pure _ _
   |some s=>
     have hs:=selected_actual_bound D io true p q C c x hc (by omega) (by omega) hx s he
     apply safe_do _ _ _ (safe_call _ .sub c s.1 (by omega) (by omega))
     rw[result_call]
     apply safe_do _ _ _ (ih s.1 s.2.1 (by omega) hs.2.1 (by omega))
     apply safe_do _ _ _ (iq (c-s.1) s.2.2 (by omega) hs.2.2 (by omega))
     exact safe_pure _ _
#print axioms recoverP_result
#print axioms recoverP_count
#print axioms recoverP_safe
end R198RecoverProgram
