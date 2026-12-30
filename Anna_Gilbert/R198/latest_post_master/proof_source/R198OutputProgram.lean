import R198RecoverProgram
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198OutputProgram
open Lean.Grind R198PrimitiveProgram R198BinProgram R198ListProgram R198RowProgram R198BitOps R198BinaryRefinement R198RecoverProgram
open GilbertQ3 GilbertOptimalRepair GilbertDPBacktrack GilbertDPSize GilbertCachedDP GilbertPlanMetric GilbertTraceGraph GilbertReturnedRepair R198TraceBits R198OutputMeter R198ListMeter
variable {V:Type}
def lengthP {α:Type}:List α→Program Nat
 |[]=>pure 0
 |_::L=>do
   let z←lengthP L
   call .add z 1
theorem lengthP_result {α:Type}(L:List α):result (lengthP L)=L.length:=by induction L <;> simp_all[lengthP,result_do,result_pure,result_call,meaning]
theorem lengthP_count {α:Type}(L:List α):(trace (lengthP L)).length=L.length:=by induction L <;> simp_all[lengthP,trace_do,trace_pure,trace_call]
theorem lengthP_safe {α:Type}(D:Nat)(L:List α)(h:L.length≤D)(hD:1≤D):Safe D (lengthP L):=by
 induction L with
 |nil=>exact safe_pure D _
 |cons a L ih=>
   unfold lengthP
   apply safe_do D _ _ (ih (by simp at h;omega))
   rw[lengthP_result]
   exact safe_call D .add L.length 1 (by simp at h;omega) hD
def firstP : List (List Bin)→Program (Option Nat)
 |[]=>pure none
 |r::rs=>
   if r=[] then do
     let q←firstP rs
     match q with
     |none=>pure none
     |some c=>do
       let n←call .add c 1
       pure (some n)
   else pure (some 0)
theorem firstP_result (L:List (List Bin)):result (firstP L)=firstNonempty L:=by
 induction L with
 |nil=>rfl
 |cons r rs ih=>
   by_cases h:r=[]
   · simp only[firstP,firstNonempty,if_pos h,result_do,ih]
     cases he:firstNonempty rs <;> simp[result_pure,result_do,result_call,meaning]
   · simp[firstP,firstNonempty,h,result_pure]
theorem firstP_count (L:List (List Bin)):(trace (firstP L)).length≤(meterFirst L).2:=by
 induction L with
 |nil=>simp[firstP,trace_pure,meterFirst]
 |cons r rs ih=>
   by_cases h:r=[]
   · simp only[firstP,if_pos h,trace_do,firstP_result,meterFirst]
     cases he:firstNonempty rs <;> simp[trace_pure,trace_do,trace_call] <;> omega
   · simp[firstP,meterFirst,h,trace_pure]
theorem firstP_safe (D:Nat)(L:List (List Bin))(h:L.length≤D)(hD:1≤D):Safe D (firstP L):=by
 induction L with
 |nil=>exact safe_pure D _
 |cons r rs ih=>
   by_cases he:r=[]
   · simp only[firstP,if_pos he]
     apply safe_do D _ _ (ih (by simp at h;omega))
     rw[firstP_result]
     cases hA:firstNonempty rs with
     |none=>exact safe_pure D _
     |some c=>
       have hI:=nonempty_index ((scan_some rs c).mp hA).1
       apply safe_do D _ _ (safe_call D .add c 1 (by simp at h;omega) hD)
       exact safe_pure D _
   · simp only[firstP,if_neg he]
     exact safe_pure D _
def maxP (w:V→V→Nat):EList V→Program Nat
 |[]=>pure 1
 |e::E=>do
   let m←maxP w E
   call .max (w e.1 e.2) m
theorem maxP_result (w:V→V→Nat)(E:EList V):result (maxP w E)=maxInput w E:=by
 induction E with
 |nil=>rfl
 |cons e E ih=>simp[maxP,result_do,result_call,meaning,ih,maxInput]
theorem maxP_count (w:V→V→Nat)(E:EList V):(trace (maxP w E)).length≤(meterMax w E).2:=by
 induction E with
 |nil=>simp[maxP,trace_pure,meterMax]
 |cons e E ih=>simp only[maxP,trace_do,trace_call,List.length_append,List.length_cons,List.length_nil,meterMax];omega
theorem maxInput_le_of (D:Nat)(w:V→V→Nat)(E:EList V)(h:∀e∈E,w e.1 e.2≤D)(hD:1≤D):maxInput w E≤D:=by
 induction E with
 |nil=>exact hD
 |cons e E ih=>
   change max (w e.1 e.2) (maxInput w E)≤D
   exact Nat.max_le.mpr ⟨h e List.mem_cons_self,ih (fun f hf=>h f (List.mem_cons_of_mem _ hf))⟩
theorem maxP_safe (D:Nat)(w:V→V→Nat)(E:EList V)(h:∀e∈E,w e.1 e.2≤D)(hD:1≤D):Safe D (maxP w E):=by
 induction E with
 |nil=>exact safe_pure D _
 |cons e E ih=>
   unfold maxP
   have ht:∀f∈E,w f.1 f.2≤D:=fun f hf=>h f (List.mem_cons_of_mem _ hf)
   apply safe_do D _ _ (ih ht)
   rw[maxP_result]
   exact safe_call D .max _ _ (h e List.mem_cons_self) (maxInput_le_of D w E ht hD)
def outputP : Plan→Trace→Program (List Nat)
 |.leaf w,.leaf x=>do
   let h←boolCall .eq w 0
   pure (if h then [] else [x])
 |.par p q,.par _ l r=>do
   let a←outputP p l
   let b←outputP q r
   pure (a++b)
 |.ser p q,.ser _ _ _ l r=>do
   let a←outputP p l
   let b←outputP q r
   pure (a++b)
 |_,_=>pure []
theorem outputP_result (p:Plan)(tr:Trace):result (outputP p tr)=outputValues p tr:=by
 induction p generalizing tr with
 |leaf w=>cases tr <;> simp[outputP,result_do,boolCall_eq,result_pure,outputValues]
 |par p q ih iq=>cases tr <;> simp[outputP,result_do,result_pure,ih,iq,outputValues]
 |ser p q ih iq=>cases tr <;> simp[outputP,result_do,result_pure,ih,iq,outputValues]
theorem outputP_count (p:Plan)(tr:Trace):(trace (outputP p tr)).length≤(meterOutput p tr).2:=by
 induction p generalizing tr with
 |leaf w=>cases tr <;> simp[outputP,trace_do,boolCall_trace,trace_pure,meterOutput]
 |par p q ih iq=>
   cases tr with
   |leaf x=>simp[outputP,trace_pure,meterOutput]
   |ser a u v l r=>simp[outputP,trace_pure,meterOutput]
   |par a l r=>
     have hl:=ih l
     have hr:=iq r
     simp only[outputP,trace_do,trace_pure,List.append_nil,List.length_append,meterOutput]
     omega
 |ser p q ih iq=>
   cases tr with
   |leaf x=>simp[outputP,trace_pure,meterOutput]
   |par a l r=>simp[outputP,trace_pure,meterOutput]
   |ser a u v l r=>
     have hl:=ih l
     have hr:=iq r
     simp only[outputP,trace_do,trace_pure,List.append_nil,List.length_append,meterOutput]
     omega
theorem outputP_safe (D:Nat)(p:Plan)(tr:Trace)(h:weightSum p≤D):Safe D (outputP p tr):=by
 induction p generalizing tr with
 |leaf w=>
   cases tr with
   |leaf x=>
     unfold outputP
     apply safe_do D _ _ (boolCall_safe D .eq w 0 h (by omega))
     exact safe_pure D _
   |par a l r=>exact safe_pure D _
   |ser a u v l r=>exact safe_pure D _
 |par p q ih iq=>
   change weightSum p+weightSum q≤D at h
   cases tr with
   |leaf x=>exact safe_pure D _
   |ser a u v l r=>exact safe_pure D _
   |par a l r=>
     unfold outputP
     apply safe_do D _ _ (ih l (by omega))
     apply safe_do D _ _ (iq r (by omega))
     exact safe_pure D _
 |ser p q ih iq=>
   change weightSum p+weightSum q≤D at h
   cases tr with
   |leaf x=>exact safe_pure D _
   |par a l r=>exact safe_pure D _
   |ser a u v l r=>
     unfold outputP
     apply safe_do D _ _ (ih l (by omega))
     apply safe_do D _ _ (iq r (by omega))
     exact safe_pure D _
theorem output_values_safe (D C:Nat)(p:Plan)(tr:Trace)(h:TraceSafe D C tr):
 ∀n∈outputValues p tr,n≤D:=by
 induction p generalizing tr with
 |leaf w=>
   cases tr with
   |leaf x=>
     intro n hn
     by_cases he:w=0
     · simp[outputValues,he] at hn
     · simp[outputValues,he] at hn
       subst n
       exact h
   |par a l r=>simp[outputValues]
   |ser a u v l r=>simp[outputValues]
 |par p q ih iq=>
   cases tr with
   |leaf x=>simp[outputValues]
   |ser a u v l r=>simp[outputValues]
   |par a l r=>
     intro n hn
     rw[outputValues] at hn
     rcases List.mem_append.mp hn with hl|hr
     · exact ih l h.2.1 n hl
     · exact iq r h.2.2 n hr
 |ser p q ih iq=>
   cases tr with
   |leaf x=>simp[outputValues]
   |par a l r=>simp[outputValues]
   |ser a u v l r=>
     intro n hn
     rw[outputValues] at hn
     rcases List.mem_append.mp hn with hl|hr
     · exact ih l h.2.2.2.1 n hl
     · exact iq r h.2.2.2.2 n hr
def clampOneP (M n:Nat):Program Nat:=do
 let x←call .max 1 n
 call .min M x
def clampP (M:Nat)(ns:List Nat):Program (List Nat):=mapP (clampOneP M) ns
theorem clampOne_result (M n:Nat):result (clampOneP M n)=min M (max 1 n):=by simp[clampOneP,result_do,result_call,meaning]
theorem clampP_result (M:Nat)(ns:List Nat):result (clampP M ns)=clampOutput M ns:=by simp[clampP,mapP_result,clampOne_result,clampOutput]
theorem clampP_count (M:Nat)(ns:List Nat):
 (trace (clampP M ns)).length≤(meterMap (fun n=>min M (max 1 n)) ns).2:=by
 have h:=mapP_count (clampOneP M) ns 2 (by intro n hn;simp[clampOneP,trace_do,trace_call])
 rw[(meterMap_exact _ _).2]
 unfold clampP
 omega
theorem clampP_safe (D M:Nat)(ns:List Nat)(hM:M≤D)(hD:1≤D)(hns:∀n∈ns,n≤D):Safe D (clampP M ns):=by
 unfold clampP
 apply mapP_safe
 intro n hn
 unfold clampOneP
 apply safe_do D _ _ (safe_call D .max 1 n hD (hns n hn))
 rw[result_call]
 exact safe_call D .min M (max 1 n) hM (Nat.max_le.mpr ⟨hD,hns n hn⟩)
#print axioms lengthP_result
#print axioms lengthP_count
#print axioms lengthP_safe
#print axioms firstP_result
#print axioms firstP_count
#print axioms firstP_safe
#print axioms maxP_result
#print axioms maxP_count
#print axioms maxInput_le_of
#print axioms maxP_safe
#print axioms outputP_result
#print axioms outputP_count
#print axioms outputP_safe
#print axioms output_values_safe
#print axioms clampOne_result
#print axioms clampP_result
#print axioms clampP_count
#print axioms clampP_safe
end R198OutputProgram
