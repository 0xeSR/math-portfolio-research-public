import R198BinProgram
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198ListProgram
open Lean.Grind R198PrimitiveProgram R198BinProgram R198BinaryRefinement GilbertQ3 GilbertDPSize GilbertDPWork R198ListMeter
def mapP {α β:Type}(f:α→Program β):List α→Program (List β)
 |[]=>pure []
 |a::L=>do
   let x←f a
   let xs←mapP f L
   pure (x::xs)
def flatMapP {α β:Type}(f:α→Program (List β)):List α→Program (List β)
 |[]=>pure []
 |a::L=>do
   let x←f a
   let xs←flatMapP f L
   pure (x++xs)
theorem mapP_result {α β:Type}(f:α→Program β)(L:List α):
 result (mapP f L)=L.map (fun a=>result (f a)):=by
 induction L with
 |nil=>rfl
 |cons a L ih=>simp [mapP,result_do,result_pure,ih]
theorem flatMapP_result {α β:Type}(f:α→Program (List β))(L:List α):
 result (flatMapP f L)=L.flatMap (fun a=>result (f a)):=by
 induction L with
 |nil=>rfl
 |cons a L ih=>simp [flatMapP,result_do,result_pure,ih]
theorem mapP_safe {α β:Type}(D:Nat)(f:α→Program β)(L:List α)(h:∀a∈L,Safe D (f a)):
 Safe D (mapP f L):=by
 induction L with
 |nil=>exact safe_pure D _
 |cons a L ih=>
   unfold mapP
   apply safe_do D _ _ (h a List.mem_cons_self)
   apply safe_do D _ _ (ih (fun b hb=>h b (List.mem_cons_of_mem _ hb)))
   exact safe_pure D _
theorem flatMapP_safe {α β:Type}(D:Nat)(f:α→Program (List β))(L:List α)(h:∀a∈L,Safe D (f a)):
 Safe D (flatMapP f L):=by
 induction L with
 |nil=>exact safe_pure D _
 |cons a L ih=>
   unfold flatMapP
   apply safe_do D _ _ (h a List.mem_cons_self)
   apply safe_do D _ _ (ih (fun b hb=>h b (List.mem_cons_of_mem _ hb)))
   exact safe_pure D _
theorem mapP_count {α β:Type}(f:α→Program β)(L:List α)(B:Nat)(h:∀a∈L,(trace (f a)).length≤B):
 (trace (mapP f L)).length≤L.length*B:=by
 induction L with
 |nil=>simp[mapP,trace_pure]
 |cons a L ih=>
   have ha:=h a List.mem_cons_self
   have ht:=ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
   simp only[mapP,trace_do,trace_pure,List.append_nil,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
   omega
theorem flatMapP_count {α β:Type}(f:α→Program (List β))(L:List α)(B:Nat)(h:∀a∈L,(trace (f a)).length≤B):
 (trace (flatMapP f L)).length≤L.length*B:=by
 induction L with
 |nil=>simp[flatMapP,trace_pure]
 |cons a L ih=>
   have ha:=h a List.mem_cons_self
   have ht:=ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
   simp only[flatMapP,trace_do,trace_pure,List.append_nil,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
   omega
theorem bounded_mono (D E:Nat)(i:Bin)(hi:BoundedBin D i)(hDE:D≤E):BoundedBin E i:=⟨Nat.le_trans hi.1 hDE,Nat.le_trans hi.2 hDE⟩
theorem row_mono (D E:Nat)(L:List Bin)(hL:BoundedRow D L)(hDE:D≤E):BoundedRow E L:=
 fun i hi=>bounded_mono D E i (hL i hi) hDE
def putP (i:Bin):List Bin→Program (List Bin)
 |[]=>pure [i]
 |j::L=>do
   let h←crossP i j
   if h then
     let k←unionP i j
     putP k L
   else
     let rest←putP i L
     pure (j::rest)
theorem putP_result (i:Bin)(L:List Bin):result (putP i L)=put i L:=by
 induction L generalizing i with
 |nil=>rfl
 |cons j L ih=>
   by_cases h:cross i j=true
   · simp [putP,result_do,cross_exact,h,union_exact,ih,put]
   · simp [putP,result_do,cross_exact,h,result_pure,ih,put]
theorem putP_safe (D:Nat)(i:Bin)(L:List Bin)(hi:BoundedBin D i)(hL:BoundedRow D L):
 Safe D (putP i L):=by
 induction L generalizing i with
 |nil=>exact safe_pure D _
 |cons j L ih=>
   have hj:=hL j List.mem_cons_self
   have ht:BoundedRow D L:=fun b hb=>hL b (List.mem_cons_of_mem _ hb)
   unfold putP
   apply safe_do D _ _ (cross_safe D i j hi hj)
   rw[cross_exact]
   by_cases h:cross i j=true
   · simp only[if_pos h]
     apply safe_do D _ _ (union_safe D i j hi hj)
     rw[union_exact]
     exact ih _ (bounded_union D i j hi hj) ht
   · simp only[if_neg h]
     apply safe_do D _ _ (ih i hi ht)
     exact safe_pure D _
theorem putP_count (i:Bin)(L:List Bin):(trace (putP i L)).length≤4*L.length:=by
 induction L generalizing i with
 |nil=>simp[putP,trace_pure]
 |cons j L ih=>
   by_cases h:cross i j=true
   · simp only[putP,trace_do,cross_exact,if_pos h,union_exact,cross_trace,union_trace,List.length_append,List.length_cons,List.length_nil]
     have hh:=ih (unionBin i j)
     omega
   · simp only[putP,trace_do,cross_exact,if_neg h,trace_pure,List.append_nil,cross_trace,List.length_append,List.length_cons,List.length_nil]
     have hh:=ih i
     omega
def tidyP : List Bin→Program (List Bin)
 |[]=>pure []
 |i::L=>do
   let T←tidyP L
   let h←validP i
   if h then putP i T else pure T
theorem tidyP_result (L:List Bin):result (tidyP L)=tidy L:=by
 induction L with
 |nil=>rfl
 |cons i L ih=>
   by_cases h:valid i=true
   · simp [tidyP,result_do,ih,valid_exact,putP_result,h,tidy]
   · simp [tidyP,result_do,ih,valid_exact,result_pure,h,tidy]
theorem tidyP_safe (D:Nat)(L:List Bin)(hL:BoundedRow D L):Safe D (tidyP L):=by
 induction L with
 |nil=>exact safe_pure D _
 |cons i L ih=>
   have hi:=hL i List.mem_cons_self
   have ht:BoundedRow D L:=fun j hj=>hL j (List.mem_cons_of_mem _ hj)
   unfold tidyP
   apply safe_do D _ _ (ih ht)
   rw[tidyP_result]
   apply safe_do D _ _ (valid_safe D i hi)
   rw[valid_exact]
   by_cases h:valid i=true
   · simp only[if_pos h]
     exact putP_safe D i _ hi (bounded_tidy D L ht)
   · simp only[if_neg h]
     exact safe_pure D _
theorem tidyP_count (L:List Bin):(trace (tidyP L)).length≤4*(meteredTidy L).2:=by
 induction L with
 |nil=>simp[tidyP,trace_pure,meteredTidy]
 |cons i L ih=>
   by_cases h:valid i=true
   · simp only[tidyP,trace_do,tidyP_result,valid_exact,if_pos h,valid_trace,List.length_append,List.length_cons,List.length_nil,meteredTidy,meteredTidy_exact]
     have hh:=putP_count i (tidy L)
     have hp:=(meteredPut_exact i (tidy L)).2
     omega
   · simp only[tidyP,trace_do,tidyP_result,valid_exact,if_neg h,valid_trace,trace_pure,List.append_nil,List.length_append,List.length_cons,List.length_nil,meteredTidy]
     omega
def combineP (ser:Bool)(L R:List Bin):Program (List Bin):=
 flatMapP (fun i=>mapP (fun j=>if ser then joinP i j else bothP i j) R) L
theorem combineP_result (ser:Bool)(L R:List Bin):result (combineP ser L R)=combine ser L R:=by
 unfold combineP combine
 rw[flatMapP_result]
 congr 1
 funext i
 rw[mapP_result]
 congr 1
 funext j
 cases ser <;> simp[join_exact,both_exact]
theorem combineP_safe (D:Nat)(ser:Bool)(L R:List Bin)(hL:BoundedRow D L)(hR:BoundedRow D R):
 Safe D (combineP ser L R):=by
 unfold combineP
 apply flatMapP_safe
 intro i hi
 apply mapP_safe
 intro j hj
 cases ser
 · exact both_safe D i j (hL i hi) (hR j hj)
 · exact join_safe D i j (hL i hi) (hR j hj)
theorem combineP_count (ser:Bool)(L R:List Bin):(trace (combineP ser L R)).length≤L.length*(4*R.length):=by
 unfold combineP
 apply flatMapP_count
 intro i hi
 have h:=mapP_count (fun j=>if ser then joinP i j else bothP i j) R 4 (by
   intro j hj
   cases ser <;> simp[join_trace,both_trace])
 omega
#print axioms mapP_result
#print axioms flatMapP_result
#print axioms mapP_safe
#print axioms flatMapP_safe
#print axioms mapP_count
#print axioms flatMapP_count
#print axioms bounded_mono
#print axioms row_mono
#print axioms putP_result
#print axioms putP_safe
#print axioms putP_count
#print axioms tidyP_result
#print axioms tidyP_safe
#print axioms tidyP_count
#print axioms combineP_result
#print axioms combineP_safe
#print axioms combineP_count
end R198ListProgram
