import R198CandidateProgram
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198ChoiceProgram
open Lean.Grind R198PrimitiveProgram R198BinProgram R198ListProgram R198RowProgram R198BitOps R198BinaryRefinement R198RecoveryPrimitives R198CandidateProgram
open GilbertQ3 GilbertDPBacktrack GilbertDPSize GilbertCachedDP R198ScanMeter R198ListMeter R198RecoveryMeter R198TraceBits
def choiceP (L R:List (List Bin))(c t:Nat)(ser:Bool)(s:ChoiceTriple):Program Bool:=do
 let h←boolCall .le s.1 c
 let b←call .sub c s.1
 let l←readP L s.1
 let r←readP R b
 let a←containsP l s.2.1
 let b'←containsP r s.2.2
 let z←decisionP ser s.2.1 s.2.2 t
 pure (h&&a&&b'&&z)
theorem choiceP_result (L R:List (List Bin))(c t:Nat)(ser:Bool)(s:ChoiceTriple):
 result (choiceP L R c t ser s)=cacheChoice L R c t ser s:=by
 simp[choiceP,result_do,boolCall_le,result_call,meaning,readP_result,contains_result,decision_result,result_pure,cacheChoice]
theorem choiceP_count (L R:List (List Bin))(c t:Nat)(ser:Bool)(s:ChoiceTriple):
 (trace (choiceP L R c t ser s)).length≤2*(meterChoice L R c t ser s).2:=by
 have h1:=readP_count L s.1
 have h2:=readP_count R (c-s.1)
 have h3:=contains_count (GilbertQ3.read L s.1) s.2.1
 have h4:=contains_count (GilbertQ3.read R (c-s.1)) s.2.2
 have h5:=decision_count ser s.2.1 s.2.2 t
 simp only[choiceP,trace_do,boolCall_trace,trace_call,result_call,meaning,readP_result,trace_pure,List.append_nil,List.length_append,List.length_cons,List.length_nil,meterChoice,meteredRead_exact]
 omega
theorem choiceP_safe (D C:Nat)(L R:List (List Bin))(c t:Nat)(ser:Bool)(s:ChoiceTriple)
 (hc:c≤C)(hC:C+1≤D)(ht:t≤D)(ha:s.1≤c)(hu:s.2.1≤D)(hv:s.2.2≤D)
 (hL:∀a,a≤C→BoundedRow D (GilbertQ3.read L a))(hR:∀a,a≤C→BoundedRow D (GilbertQ3.read R a)):
 Safe (2*D) (choiceP L R c t ser s):=by
 unfold choiceP
 apply safe_do _ _ _ (boolCall_safe _ .le s.1 c (by omega) (by omega))
 apply safe_do _ _ _ (safe_call _ .sub c s.1 (by omega) (by omega))
 rw[result_call]
 apply safe_do _ _ _ (readP_safe _ L s.1 (by omega) (by omega))
 rw[readP_result]
 apply safe_do _ _ _ (readP_safe _ R (c-s.1) (by omega) (by omega))
 rw[readP_result]
 apply safe_do _ _ _ (contains_safe _ _ s.2.1 (row_mono D (2*D) _ (hL _ (by omega)) (by omega)) (by omega))
 apply safe_do _ _ _ (contains_safe _ _ s.2.2 (row_mono D (2*D) _ (hR _ (by omega)) (by omega)) (by omega))
 apply safe_do _ _ _ (decision_safe D ser s.2.1 s.2.2 t hu hv ht)
 exact safe_pure _ _
def selectP (f:ChoiceTriple→Program Bool):List ChoiceTriple→Program (Option ChoiceTriple)
 |[]=>pure none
 |a::A=>do
   let z←f a
   if z then pure (some a) else selectP f A
theorem selectP_result (f:ChoiceTriple→Program Bool)(L:List ChoiceTriple):
 result (selectP f L)=select L (fun a=>result (f a)):=by
 induction L with
 |nil=>rfl
 |cons a L ih=>
   by_cases h:result (f a)=true <;> simp[selectP,result_do,result_pure,select,h,ih]
theorem selectP_safe (D:Nat)(f:ChoiceTriple→Program Bool)(L:List ChoiceTriple)(h:∀a∈L,Safe D (f a)):
 Safe D (selectP f L):=by
 induction L with
 |nil=>exact safe_pure D _
 |cons a L ih=>
   unfold selectP
   apply safe_do D _ _ (h a List.mem_cons_self)
   by_cases ha:result (f a)=true
   · simp only[if_pos ha];exact safe_pure D _
   · simp only[if_neg ha];exact ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
theorem selectP_count (f:ChoiceTriple→Program Bool)(g:ChoiceTriple→Bool×Nat)(L:List ChoiceTriple)(A:Nat)
 (hR:∀a∈L,result (f a)=(g a).1)(hC:∀a∈L,(trace (f a)).length≤A*(g a).2):
 (trace (selectP f L)).length≤A*(meterSelect g L).2:=by
 induction L with
 |nil=>simp[selectP,trace_pure,meterSelect]
 |cons a L ih=>
   have he:=hR a List.mem_cons_self
   have hc:=hC a List.mem_cons_self
   have hT:=ih (fun b hb=>hR b (List.mem_cons_of_mem _ hb)) (fun b hb=>hC b (List.mem_cons_of_mem _ hb))
   by_cases h:(g a).1=true
   · simp only[selectP,trace_do,he,if_pos h,trace_pure,List.append_nil,meterSelect,Nat.mul_add]
     omega
   · simp only[selectP,trace_do,he,if_neg h,List.length_append,meterSelect,Nat.mul_add]
     omega
def nodeSelectP (ser:Bool)(L R:List (List Bin))(c t:Nat):Program (Option ChoiceTriple):=do
 let A←candidatesP ser L R c t
 selectP (choiceP L R c t ser) A
theorem nodeSelectP_result (ser:Bool)(L R:List (List Bin))(c t:Nat):
 result (nodeSelectP ser L R c t)=select (candidateList ser L R c t) (cacheChoice L R c t ser):=by
 simp[nodeSelectP,result_do,candidates_result,selectP_result,choiceP_result]
theorem nodeSelectP_count (ser:Bool)(L R:List (List Bin))(c t:Nat):
 (trace (nodeSelectP ser L R c t)).length≤5*(meterNodeSelect ser L R c t).2:=by
 have h1:=candidates_count ser L R c t
 have h2:=selectP_count (choiceP L R c t ser) (meterChoice L R c t ser) (candidateList ser L R c t) 2
    (fun s hs=>(choiceP_result L R c t ser s).trans (meterChoice_exact L R c t ser s).symm)
    (fun s hs=>choiceP_count L R c t ser s)
 simp only[nodeSelectP,trace_do,candidates_result,List.length_append,meterNodeSelect,meterCandidates_exact]
 omega
theorem actual_candidate_bound (D:Nat)(io ser:Bool)(p q:Plan)(C c t:Nat)(hc:c≤C)(hp:weightSum p≤D)(hq:weightSum q≤D)(ht:t≤D)
 (s:ChoiceTriple)(hs:s∈candidateList ser (rows (cache io C p)) (rows (cache io C q)) c t):
 s.1≤c∧s.2.1≤D∧s.2.2≤D:=by
 cases ser
 · exact parallel_candidates_bounded c t D ht s hs
 · exact all_series_candidates_bounded io p q C c t D hc hp hq ht s hs
theorem nodeSelectP_safe (D:Nat)(io ser:Bool)(p q:Plan)(C c t:Nat)(hc:c≤C)(hC:C+1≤D)(ht:t≤D)
 (hp:weightSum p≤D)(hq:weightSum q≤D):
 Safe (2*D) (nodeSelectP ser (rows (cache io C p)) (rows (cache io C q)) c t):=by
 let L:=rows (cache io C p)
 let R:=rows (cache io C q)
 have hL:∀a,a≤C→BoundedRow D (GilbertQ3.read L a):=fun a ha=>row_mono _ _ _ (bounded_cached io p C a ha) hp
 have hR:∀a,a≤C→BoundedRow D (GilbertQ3.read R a):=fun a ha=>row_mono _ _ _ (bounded_cached io q C a ha) hq
 unfold nodeSelectP
 apply safe_do _ _ _ (safe_mono D (2*D) _ (candidates_safe D C ser L R c t hc hC ht hL hR) (by omega))
 rw[candidates_result]
 apply selectP_safe
 intro s hs
 have hh:=actual_candidate_bound D io ser p q C c t hc hp hq ht s hs
 exact choiceP_safe D C L R c t ser s hc hC ht hh.1 hh.2.1 hh.2.2 hL hR
theorem selected_actual_bound (D:Nat)(io ser:Bool)(p q:Plan)(C c t:Nat)(hc:c≤C)
 (hp:weightSum p≤D)(hq:weightSum q≤D)(ht:t≤D)(s:ChoiceTriple)
 (hs:result (nodeSelectP ser (rows (cache io C p)) (rows (cache io C q)) c t)=some s):
 s.1≤c∧s.2.1≤D∧s.2.2≤D:=by
 rw[nodeSelectP_result] at hs
 exact actual_candidate_bound D io ser p q C c t hc hp hq ht s (List.mem_of_find?_eq_some hs)
#print axioms choiceP_result
#print axioms choiceP_count
#print axioms choiceP_safe
#print axioms selectP_result
#print axioms selectP_safe
#print axioms selectP_count
#print axioms nodeSelectP_result
#print axioms nodeSelectP_count
#print axioms actual_candidate_bound
#print axioms nodeSelectP_safe
#print axioms selected_actual_bound
end R198ChoiceProgram
