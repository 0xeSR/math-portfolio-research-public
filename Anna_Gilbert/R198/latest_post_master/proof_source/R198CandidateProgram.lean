import R198RecoveryPrimitives
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198CandidateProgram
open Lean.Grind R198PrimitiveProgram R198BinProgram R198ListProgram R198RowProgram R198BitOps R198BinaryRefinement R198RecoveryPrimitives
open GilbertQ3 GilbertDPBacktrack GilbertDPSize GilbertCachedDP R198ScanMeter R198ListMeter R198RecoveryMeter R198TraceBits
theorem mapP_meter {α β:Type}(f:α→Program β)(g:α→β)(L:List α)(A:Nat)(h:∀a∈L,(trace (f a)).length≤2*A):
 (trace (mapP f L)).length≤A*(meterMap g L).2:=by
 rw[(meterMap_exact g L).2]
 have h1:=mapP_count f L (2*A) h
 have h2:L.length*(2*A)≤A*(2*L.length+1):=by
   calc
     L.length*(2*A)=A*(2*L.length):=by ac_rfl
     _≤A*(2*L.length+1):=Nat.mul_le_mul_left _ (by omega)
 exact Nat.le_trans h1 h2
theorem flatMapP_meter {α β:Type}(f:α→Program (List β))(g:α→List β×Nat)(L:List α)(A:Nat)
 (h:∀a∈L,(trace (f a)).length≤A*(g a).2):
 (trace (flatMapP f L)).length≤A*(meterFlatMap g L).2:=by
 induction L with
 |nil=>simp[flatMapP,trace_pure,meterFlatMap]
 |cons a L ih=>
   have ha:=h a List.mem_cons_self
   have hT:=ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
   simp only[flatMapP,trace_do,trace_pure,List.append_nil,List.length_append,meterFlatMap]
   have hb:=Nat.mul_le_mul_left A (show (g a).2+(meterFlatMap g L).2≤(g a).2+(meterFlatMap g L).2+(meterAppend (g a).1 (meterFlatMap g L).1).2+1 by omega)
   rw[Nat.mul_add] at hb
   omega
def splitTripleP (a:Nat)(i j:Bin)(t:Nat):Program ChoiceTriple:=do
 let p←splitP i j t
 pure (a,p.1,p.2)
theorem splitTriple_result (a:Nat)(i j:Bin)(t:Nat):
 result (splitTripleP a i j t)=(a,(splitPoint i j t).1,(splitPoint i j t).2):=by simp[splitTripleP,result_do,split_result,result_pure]
theorem splitTriple_count (a:Nat)(i j:Bin)(t:Nat):(trace (splitTripleP a i j t)).length=10:=by simp[splitTripleP,trace_do,trace_pure,split_count]
theorem splitTriple_safe (D a:Nat)(i j:Bin)(t:Nat)(hi:BoundedBin D i)(hj:BoundedBin D j)(ht:t≤D):
 Safe D (splitTripleP a i j t):=by
 unfold splitTripleP
 apply safe_do D _ _ (split_safe D i j t hi hj ht)
 exact safe_pure D _
def pairsP (a t:Nat)(L R:List Bin):Program (List ChoiceTriple):=
 flatMapP (fun i=>mapP (fun j=>splitTripleP a i j t) R) L
theorem pairsP_result (a t:Nat)(L R:List Bin):result (pairsP a t L R)=
 L.flatMap (fun i=>R.map (fun j=>(a,(splitPoint i j t).1,(splitPoint i j t).2))):=by
 simp [pairsP,flatMapP_result,mapP_result,splitTriple_result]
theorem pairsP_safe (D a t:Nat)(L R:List Bin)(hL:BoundedRow D L)(hR:BoundedRow D R)(ht:t≤D):
 Safe D (pairsP a t L R):=by
 unfold pairsP
 apply flatMapP_safe
 intro i hi
 apply mapP_safe
 intro j hj
 exact splitTriple_safe D a i j t (hL i hi) (hR j hj) ht
theorem pairsP_count (a t:Nat)(L R:List Bin):
 (trace (pairsP a t L R)).length≤5*(meterFlatMap (fun i=>meterMap (fun j=>(a,(splitPoint i j t).1,(splitPoint i j t).2)) R) L).2:=by
 unfold pairsP
 apply flatMapP_meter
 intro i hi
 apply mapP_meter
 intro j hj
 rw[splitTriple_count]
 decide
def seriesRowP (L R:List (List Bin))(c t a:Nat):Program (List ChoiceTriple):=do
 let b←call .sub c a
 let l←readP L a
 let r←readP R b
 pairsP a t l r
theorem seriesRowP_result (L R:List (List Bin))(c t a:Nat):result (seriesRowP L R c t a)=(meterSeriesRow L R c t a).1:=by
 simp[seriesRowP,result_do,result_call,meaning,readP_result,pairsP_result,meterSeriesRow_exact]
theorem seriesRowP_count (L R:List (List Bin))(c t a:Nat):
 (trace (seriesRowP L R c t a)).length≤5*(meterSeriesRow L R c t a).2:=by
 have h1:=readP_count L a
 have h2:=readP_count R (c-a)
 have h3:=pairsP_count a t (GilbertQ3.read L a) (GilbertQ3.read R (c-a))
 simp only[seriesRowP,trace_do,trace_call,result_call,meaning,readP_result,List.length_append,List.length_cons,List.length_nil,meterSeriesRow,meteredRead_exact]
 omega
theorem seriesRowP_safe (D C:Nat)(L R:List (List Bin))(c t a:Nat)(hc:c≤C)(ha:a≤c)(hC:C+1≤D)(ht:t≤D)
 (hL:∀a,a≤C→BoundedRow D (GilbertQ3.read L a))(hR:∀a,a≤C→BoundedRow D (GilbertQ3.read R a)):
 Safe D (seriesRowP L R c t a):=by
 unfold seriesRowP
 apply safe_do D _ _ (safe_call D .sub c a (by omega) (by omega))
 rw[result_call]
 apply safe_do D _ _ (readP_safe D L a (by omega) (by omega))
 rw[readP_result]
 apply safe_do D _ _ (readP_safe D R (c-a) (by omega) (by omega))
 rw[readP_result]
 exact pairsP_safe D a t _ _ (hL _ (by omega)) (hR _ (by omega)) ht
def seriesP (L R:List (List Bin))(c t:Nat):Program (List ChoiceTriple):=do
 let A←budgetsP c
 flatMapP (seriesRowP L R c t) A
theorem seriesP_result (L R:List (List Bin))(c t:Nat):result (seriesP L R c t)=seriesCacheCandidates L R c t:=by
 simp[seriesP,result_do,budgets_result,flatMapP_result,seriesRowP_result,meterSeriesRow_exact,seriesCacheCandidates]
theorem seriesP_count (L R:List (List Bin))(c t:Nat):
 (trace (seriesP L R c t)).length≤5*(meterSeries L R c t).2:=by
 have h:=flatMapP_meter (seriesRowP L R c t) (meterSeriesRow L R c t) (List.range (c+1)) 5
   (fun a ha=>seriesRowP_count L R c t a)
 simp only[seriesP,trace_do,budgets_count,budgets_result,List.length_append,meterSeries]
 omega
theorem seriesP_safe (D C:Nat)(L R:List (List Bin))(c t:Nat)(hc:c≤C)(hC:C+1≤D)(ht:t≤D)
 (hL:∀a,a≤C→BoundedRow D (GilbertQ3.read L a))(hR:∀a,a≤C→BoundedRow D (GilbertQ3.read R a)):
 Safe D (seriesP L R c t):=by
 unfold seriesP
 apply safe_do D _ _ (budgets_safe D c (by omega))
 rw[budgets_result]
 apply flatMapP_safe
 intro a ha
 exact seriesRowP_safe D C L R c t a hc (by have h:=List.mem_range.mp ha;omega) hC ht hL hR
def parallelP (c t:Nat):Program (List ChoiceTriple):=do
 let A←budgetsP c
 pure (A.map (fun a=>(a,t,t)))
theorem parallelP_result (c t:Nat):result (parallelP c t)=parallelCandidates c t:=by simp[parallelP,result_do,budgets_result,result_pure,parallelCandidates]
theorem parallelP_count (c t:Nat):(trace (parallelP c t)).length≤5*(meterParallel c t).2:=by
 simp only[parallelP,trace_do,budgets_count,trace_pure,List.append_nil,(meterParallel_exact c t).2]
 omega
theorem parallelP_safe (D c t:Nat)(hc:c+1≤D):Safe D (parallelP c t):=by
 unfold parallelP
 apply safe_do D _ _ (budgets_safe D c hc)
 exact safe_pure D _
def candidatesP (ser:Bool)(L R:List (List Bin))(c t:Nat):Program (List ChoiceTriple):=
 if ser then seriesP L R c t else parallelP c t
theorem candidates_result (ser:Bool)(L R:List (List Bin))(c t:Nat):result (candidatesP ser L R c t)=candidateList ser L R c t:=by cases ser <;> simp[candidatesP,seriesP_result,parallelP_result,candidateList]
theorem candidates_count (ser:Bool)(L R:List (List Bin))(c t:Nat):(trace (candidatesP ser L R c t)).length≤5*(meterCandidates ser L R c t).2:=by
 cases ser
 · exact parallelP_count c t
 · exact seriesP_count L R c t
theorem candidates_safe (D C:Nat)(ser:Bool)(L R:List (List Bin))(c t:Nat)(hc:c≤C)(hC:C+1≤D)(ht:t≤D)
 (hL:∀a,a≤C→BoundedRow D (GilbertQ3.read L a))(hR:∀a,a≤C→BoundedRow D (GilbertQ3.read R a)):
 Safe D (candidatesP ser L R c t):=by
 cases ser
 · exact parallelP_safe D c t (by omega)
 · exact seriesP_safe D C L R c t hc hC ht hL hR
#print axioms mapP_meter
#print axioms flatMapP_meter
#print axioms splitTriple_result
#print axioms splitTriple_count
#print axioms splitTriple_safe
#print axioms pairsP_result
#print axioms pairsP_safe
#print axioms pairsP_count
#print axioms seriesRowP_result
#print axioms seriesRowP_count
#print axioms seriesRowP_safe
#print axioms seriesP_result
#print axioms seriesP_count
#print axioms seriesP_safe
#print axioms parallelP_result
#print axioms parallelP_count
#print axioms parallelP_safe
#print axioms candidates_result
#print axioms candidates_count
#print axioms candidates_safe
end R198CandidateProgram
