import R198CacheProgram
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198RecoveryPrimitives
open Lean.Grind R198PrimitiveProgram R198BinProgram R198ListProgram R198RowProgram R198BitOps R198BinaryRefinement
open GilbertQ3 GilbertDPBacktrack GilbertDPSize GilbertCachedDP R198ScanMeter
def membershipP (i:Bin)(x:Nat):Program Bool:=do
 let a←boolCall .le i.lo x
 let b←boolCall .le x i.hi
 pure (a&&(i.ray||b))
def triangleP (a b t:Nat):Program Bool:=do
 let bt←call .add b t
 let at'←call .add a t
 let ab←call .add a b
 let ha←boolCall .le a bt
 let hb←boolCall .le b at'
 let ht←boolCall .le t ab
 pure (ha&&hb&&ht)
def splitP (i j:Bin)(t:Nat):Program (Nat×Nat):=do
 let m0←call .max j.lo t
 let m←call .max i.lo m0
 let d:=if j.ray then m else j.hi
 let a←call .sub j.lo t
 let b←call .sub t d
 let ab←call .max a b
 let x←call .max i.lo ab
 let c←call .sub x t
 let e←call .sub t x
 let ce←call .max c e
 let y←call .max j.lo ce
 pure (x,y)
theorem membership_result (i:Bin)(x:Nat):result (membershipP i x)=natMemB i x:=by simp[membershipP,result_do,result_pure,boolCall_le,natMemB]
theorem membership_trace (i:Bin)(x:Nat):trace (membershipP i x)=[⟨.le,i.lo,x⟩,⟨.le,x,i.hi⟩]:=by simp[membershipP,trace_do,boolCall_trace,trace_pure]
theorem membership_safe (D:Nat)(i:Bin)(x:Nat)(hi:BoundedBin D i)(hx:x≤D):Safe D (membershipP i x):=by
 intro z hz
 rw[membership_trace] at hz
 simp only[List.mem_cons,List.not_mem_nil,or_false] at hz
 rcases hz with rfl|rfl
 · exact ⟨hi.1,hx⟩
 · exact ⟨hx,hi.2⟩
theorem triangle_result (a b t:Nat):result (triangleP a b t)=natTriB a b t:=by simp[triangleP,result_do,result_call,result_pure,meaning,boolCall_le,natTriB]
theorem triangle_trace (a b t:Nat):trace (triangleP a b t)=[⟨.add,b,t⟩,⟨.add,a,t⟩,⟨.add,a,b⟩,⟨.le,a,b+t⟩,⟨.le,b,a+t⟩,⟨.le,t,a+b⟩]:=by simp[triangleP,trace_do,trace_call,boolCall_trace,result_call,meaning,trace_pure]
theorem triangle_safe (D a b t:Nat)(ha:a≤D)(hb:b≤D)(ht:t≤D):Safe (2*D) (triangleP a b t):=by
 intro z hz
 rw[triangle_trace] at hz
 simp only[List.mem_cons,List.not_mem_nil,or_false] at hz
 rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
theorem split_result (i j:Bin)(t:Nat):result (splitP i j t)=splitPoint i j t:=by simp[splitP,result_do,result_call,result_pure,meaning,splitPoint]
theorem split_trace (i j:Bin)(t:Nat):
 let m0:=max j.lo t
 let m:=max i.lo m0
 let d:=if j.ray then m else j.hi
 let a:=j.lo-t
 let b:=t-d
 let ab:=max a b
 let x:=max i.lo ab
 let c:=x-t
 let e:=t-x
 let ce:=max c e
 trace (splitP i j t)=[⟨.max,j.lo,t⟩,⟨.max,i.lo,m0⟩,⟨.sub,j.lo,t⟩,⟨.sub,t,d⟩,⟨.max,a,b⟩,⟨.max,i.lo,ab⟩,
   ⟨.sub,x,t⟩,⟨.sub,t,x⟩,⟨.max,c,e⟩,⟨.max,j.lo,ce⟩]:=by
 simp[splitP,trace_do,trace_call,result_call,meaning,trace_pure]
theorem split_count (i j:Bin)(t:Nat):(trace (splitP i j t)).length=10:=by rw[split_trace];rfl
theorem split_safe (D:Nat)(i j:Bin)(t:Nat)(hi:BoundedBin D i)(hj:BoundedBin D j)(ht:t≤D):Safe D (splitP i j t):=by
 intro z hz
 rw[split_trace] at hz
 simp only[List.mem_cons,List.not_mem_nil,or_false] at hz
 have hi0:=hi.1
 have hj0:=hj.1
 have hj1:=hj.2
 rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> (by_cases hr:j.ray=true <;> (try simp [hr]) <;> omega)
def anyP {α:Type}(f:α→Program Bool):List α→Program Bool
 |[]=>pure false
 |a::L=>do
   let z←f a
   if z then pure true else anyP f L
theorem anyP_result {α:Type}(f:α→Program Bool)(L:List α):
 result (anyP f L)=L.any (fun a=>result (f a)):=by
 induction L with
 |nil=>rfl
 |cons a L ih=>
   by_cases h:result (f a)=true <;> simp [anyP,result_do,result_pure,ih,h]
theorem anyP_safe {α:Type}(D:Nat)(f:α→Program Bool)(L:List α)(h:∀a∈L,Safe D (f a)):
 Safe D (anyP f L):=by
 induction L with
 |nil=>exact safe_pure D _
 |cons a L ih=>
   unfold anyP
   apply safe_do D _ _ (h a List.mem_cons_self)
   by_cases hf:result (f a)=true
   · simp only[if_pos hf]
     exact safe_pure D _
   · simp only[if_neg hf]
     exact ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
theorem anyP_count {α:Type}(f:α→Program Bool)(L:List α)(h:∀a∈L,(trace (f a)).length≤2):
 (trace (anyP f L)).length≤(meterAny (fun a=>result (f a)) L).2:=by
 induction L with
 |nil=>simp[anyP,trace_pure,meterAny]
 |cons a L ih=>
   have ha:=h a List.mem_cons_self
   have ht:=ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
   by_cases hf:result (f a)=true
   · simp [anyP,trace_do,trace_pure,meterAny,hf]
     exact ha
   · simp only[anyP,trace_do,if_neg hf,meterAny,List.length_append]
     omega
def containsP (L:List Bin)(x:Nat):Program Bool:=anyP (fun i=>membershipP i x) L
theorem contains_result (L:List Bin)(x:Nat):result (containsP L x)=natContainsB L x:=by simp[containsP,anyP_result,membership_result,natContainsB]
theorem contains_safe (D:Nat)(L:List Bin)(x:Nat)(hL:BoundedRow D L)(hx:x≤D):Safe D (containsP L x):=by
 unfold containsP
 exact anyP_safe D _ L (fun i hi=>membership_safe D i x (hL i hi) hx)
theorem contains_count (L:List Bin)(x:Nat):(trace (containsP L x)).length≤(meterAny (fun i=>natMemB i x) L).2:=by
 unfold containsP
 have h:=anyP_count (fun i=>membershipP i x) L (by intro i hi;simp[membership_trace])
 simpa only[membership_result] using h
def decisionP (ser:Bool)(a b t:Nat):Program Bool:=
 if ser then triangleP a b t else do
   let x←boolCall .eq a t
   let y←boolCall .eq b t
   pure (x&&y)
theorem decision_result (ser:Bool)(a b t:Nat):result (decisionP ser a b t)=
 (if ser then natTriB a b t else decide (a=t)&&decide (b=t)):=by cases ser <;> simp[decisionP,triangle_result,result_do,boolCall_eq,result_pure]
theorem decision_count (ser:Bool)(a b t:Nat):(trace (decisionP ser a b t)).length≤6:=by cases ser <;> simp[decisionP,triangle_trace,trace_do,boolCall_trace,trace_pure]
theorem decision_safe (D:Nat)(ser:Bool)(a b t:Nat)(ha:a≤D)(hb:b≤D)(ht:t≤D):Safe (2*D) (decisionP ser a b t):=by
 cases ser with
 |true=>exact triangle_safe D a b t ha hb ht
 |false=>
   unfold decisionP
   simp only[Bool.false_eq_true,if_false]
   apply safe_do _ _ _ (boolCall_safe _ .eq a t (by omega) (by omega))
   apply safe_do _ _ _ (boolCall_safe _ .eq b t (by omega) (by omega))
   exact safe_pure _ _
#print axioms membership_result
#print axioms membership_trace
#print axioms membership_safe
#print axioms triangle_result
#print axioms triangle_trace
#print axioms triangle_safe
#print axioms split_result
#print axioms split_trace
#print axioms split_count
#print axioms split_safe
#print axioms anyP_result
#print axioms anyP_safe
#print axioms anyP_count
#print axioms contains_result
#print axioms contains_safe
#print axioms contains_count
#print axioms decision_result
#print axioms decision_count
#print axioms decision_safe
end R198RecoveryPrimitives
