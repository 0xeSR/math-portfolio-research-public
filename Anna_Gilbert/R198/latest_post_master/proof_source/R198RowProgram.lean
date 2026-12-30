import R198ListProgram
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198RowProgram
open Lean.Grind R198PrimitiveProgram R198BinProgram R198ListProgram R198BitOps R198BinaryRefinement
open GilbertQ3 GilbertDPSize GilbertDPWork R198ListMeter R198CacheMeter
def readP : List (List Bin)→Nat→Program (List Bin)
 |[],_=>pure []
 |r::L,c=>do
   let z←boolCall .eq c 0
   if z then pure r else
     let a←call .sub c 1
     readP L a
theorem readP_result (L:List (List Bin))(c:Nat):result (readP L c)=GilbertQ3.read L c:=by
 induction L generalizing c with
 |nil=>simp[readP,result_pure,GilbertQ3.read]
 |cons r L ih=>
   cases c with
   |zero=>simp[readP,result_do,boolCall_eq,result_pure,GilbertQ3.read]
   |succ c=>
     simp [readP,result_do,boolCall_eq,result_call,meaning,ih,GilbertQ3.read]
theorem readP_safe (D:Nat)(L:List (List Bin))(c:Nat)(hc:c≤D)(hD:1≤D):Safe D (readP L c):=by
 induction L generalizing c with
 |nil=>exact safe_pure D _
 |cons r L ih=>
   unfold readP
   apply safe_do D _ _ (boolCall_safe D .eq c 0 hc (by omega))
   rw[boolCall_eq]
   by_cases h:c=0
   · simp only[h,decide_true,if_pos]
     exact safe_pure D _
   · simp only[h,decide_false]
     apply safe_do D _ _ (safe_call D .sub c 1 hc hD)
     rw[result_call]
     exact ih (c-1) (by omega)
theorem readP_count (L:List (List Bin))(c:Nat):(trace (readP L c)).length≤2*(meteredRead L c).2:=by
 induction L generalizing c with
 |nil=>simp[readP,trace_pure,meteredRead]
 |cons r L ih=>
   cases c with
   |zero=>simp[readP,trace_do,boolCall_eq,boolCall_trace,trace_pure,meteredRead]
   |succ c=>
     have h:=ih c
     simp [readP,trace_do,boolCall_eq,boolCall_trace,result_call,meaning,trace_call,meteredRead]
     omega
def rangeFrom : Nat→Nat→Program (List Nat)
 |0,_=>pure []
 |n+1,i=>do
   let j←call .add i 1
   let L←rangeFrom n j
   pure (i::L)
theorem rangeFrom_result (n i:Nat):result (rangeFrom n i)=List.range' i n:=by
 induction n generalizing i with
 |zero=>rfl
 |succ n ih=>simp[rangeFrom,result_do,result_call,meaning,result_pure,ih,List.range'_succ]
theorem rangeFrom_count (n i:Nat):(trace (rangeFrom n i)).length=n:=by
 induction n generalizing i with
 |zero=>rfl
 |succ n ih=>simp[rangeFrom,trace_do,trace_call,result_call,meaning,ih,trace_pure]
theorem rangeFrom_safe (D n i:Nat)(h:i+n≤D)(hD:1≤D):Safe D (rangeFrom n i):=by
 induction n generalizing i with
 |zero=>exact safe_pure D _
 |succ n ih=>
   unfold rangeFrom
   apply safe_do D _ _ (safe_call D .add i 1 (by omega) hD)
   rw[result_call]
   apply safe_do D _ _ (ih (i+1) (by omega))
   exact safe_pure D _
def budgetsP (c:Nat):Program (List Nat):=do
 let n←call .add c 1
 rangeFrom n 0
theorem budgets_result (c:Nat):result (budgetsP c)=List.range (c+1):=by
 simp[budgetsP,result_do,result_call,meaning,rangeFrom_result,List.range_eq_range']
theorem budgets_count (c:Nat):(trace (budgetsP c)).length=c+2:=by
 simp[budgetsP,trace_do,trace_call,result_call,meaning,rangeFrom_count]
theorem budgets_safe (D c:Nat)(h:c+1≤D):Safe D (budgetsP c):=by
 unfold budgetsP
 apply safe_do D _ _ (safe_call D .add c 1 (by omega) (by omega))
 rw[result_call]
 exact rangeFrom_safe D (c+1) 0 (by omega) (by omega)
def rawAuxP (ser:Bool)(L R:List (List Bin))(c:Nat):List Nat→Program (List Bin)
 |[]=>pure []
 |a::A=>do
   let b←call .sub c a
   let l←readP L a
   let r←readP R b
   let p←combineP ser l r
   let q←rawAuxP ser L R c A
   pure (p++q)
theorem rawAuxP_result (ser:Bool)(L R:List (List Bin))(c:Nat)(A:List Nat):
 result (rawAuxP ser L R c A)=A.flatMap (fun a=>combine ser (GilbertQ3.read L a) (GilbertQ3.read R (c-a))):=by
 induction A with
 |nil=>rfl
 |cons a A ih=>simp [rawAuxP,result_do,result_call,meaning,readP_result,combineP_result,ih,result_pure]
theorem rawAuxP_safe (D C:Nat)(ser:Bool)(L R:List (List Bin))(c:Nat)(A:List Nat)(hc:c≤C)(hC:C+1≤D)
 (hA:∀a∈A,a≤c)(hL:∀a,a≤C→BoundedRow D (GilbertQ3.read L a))(hR:∀a,a≤C→BoundedRow D (GilbertQ3.read R a)):
 Safe D (rawAuxP ser L R c A):=by
 induction A with
 |nil=>exact safe_pure D _
 |cons a A ih=>
   have ha:=hA a List.mem_cons_self
   unfold rawAuxP
   apply safe_do D _ _ (safe_call D .sub c a (by omega) (by omega))
   rw[result_call]
   apply safe_do D _ _ (readP_safe D L a (by omega) (by omega))
   rw[readP_result]
   apply safe_do D _ _ (readP_safe D R (c-a) (by omega) (by omega))
   rw[readP_result]
   apply safe_do D _ _ (combineP_safe D ser _ _ (hL a (by omega)) (hR (c-a) (by omega)))
   apply safe_do D _ _ (ih (fun b hb=>hA b (List.mem_cons_of_mem _ hb)))
   exact safe_pure D _
theorem combineP_meter (ser:Bool)(L R:List Bin):(trace (combineP ser L R)).length≤(meterCombine ser R L).2:=by
 have h:=combineP_count ser L R
 rw[(meterCombine_exact ser L R).2]
 have h1:=Nat.mul_le_mul_left L.length (show 4*R.length≤4*R.length+3 by omega)
 omega
theorem rawAuxP_count (ser:Bool)(L R:List (List Bin))(c:Nat)(A:List Nat):
 (trace (rawAuxP ser L R c A)).length≤4*(meterRawAux ser L R c A).2:=by
 induction A with
 |nil=>simp[rawAuxP,trace_pure,meterRawAux]
 |cons a A ih=>
   have hl:=readP_count L a
   have hr:=readP_count R (c-a)
   have hp:=combineP_meter ser (GilbertQ3.read L a) (GilbertQ3.read R (c-a))
   simp only[rawAuxP,trace_do,trace_call,result_call,meaning,readP_result,trace_pure,List.append_nil,List.length_append,List.length_cons,List.length_nil]
   simp only[meterRawAux,meteredRead_exact]
   omega
theorem rawAux_meter_lower (ser:Bool)(L R:List (List Bin))(c:Nat)(A:List Nat):
 A.length+1≤(meterRawAux ser L R c A).2:=by
 induction A with
 |nil=>exact Nat.le_refl _
 |cons a A ih=>simp only[meterRawAux,List.length_cons];omega
def rawP (ser:Bool)(L R:List (List Bin))(c:Nat):Program (List Bin):=do
 let A←budgetsP c
 rawAuxP ser L R c A
theorem rawP_result (ser:Bool)(L R:List (List Bin))(c:Nat):result (rawP ser L R c)=raw ser L R c:=by
 simp[rawP,result_do,budgets_result,rawAuxP_result,raw]
theorem rawP_safe (D C:Nat)(ser:Bool)(L R:List (List Bin))(c:Nat)(hc:c≤C)(hC:C+1≤D)
 (hL:∀a,a≤C→BoundedRow D (GilbertQ3.read L a))(hR:∀a,a≤C→BoundedRow D (GilbertQ3.read R a)):
 Safe D (rawP ser L R c):=by
 unfold rawP
 apply safe_do D _ _ (budgets_safe D c (by omega))
 rw[budgets_result]
 exact rawAuxP_safe D C ser L R c _ hc hC (by intro a ha;have h:=List.mem_range.mp ha;omega) hL hR
theorem rawP_count (ser:Bool)(L R:List (List Bin))(c:Nat):
 (trace (rawP ser L R c)).length≤5*(meterRaw ser L R c).2:=by
 have h:=rawAuxP_count ser L R c (List.range (c+1))
 have hL:=rawAux_meter_lower ser L R c (List.range (c+1))
 rw[List.length_range] at hL
 simp only[rawP,trace_do,budgets_count,budgets_result,List.length_append,meterRaw]
 omega
#print axioms readP_result
#print axioms readP_safe
#print axioms readP_count
#print axioms rangeFrom_result
#print axioms rangeFrom_count
#print axioms rangeFrom_safe
#print axioms budgets_result
#print axioms budgets_count
#print axioms budgets_safe
#print axioms rawAuxP_result
#print axioms rawAuxP_safe
#print axioms combineP_meter
#print axioms rawAuxP_count
#print axioms rawAux_meter_lower
#print axioms rawP_result
#print axioms rawP_safe
#print axioms rawP_count
end R198RowProgram
