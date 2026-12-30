import R141QuantizedMarkIntegral
namespace R141NestedSamples
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141QuantizedMarks R141PoissonMarked
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def prefixTuple {X:Type} : (r k:Nat)→(Fin (k+r)→X)→Fin r→X
 |0,_,_=>Fin.elim0
 |r+1,k,xs=>prepend (xs 0) (prefixTuple r k (fun i=>xs i.succ))
def suffixTuple {X:Type} : (r k:Nat)→(Fin (k+r)→X)→Fin k→X
 |0,_,xs=>xs
 |r+1,k,xs=>suffixTuple r k (fun i=>xs i.succ)
def joinTuple {X:Type} : (r k:Nat)→(Fin r→X)→(Fin k→X)→Fin (k+r)→X
 |0,_,_,ys=>ys
 |r+1,k,xs,ys=>prepend (xs 0) (joinTuple r k (fun i=>xs i.succ) ys)
theorem prefix_join {X:Type}(r k:Nat)(xs:Fin r→X)(ys:Fin k→X):prefixTuple r k (joinTuple r k xs ys)=xs:=by
 induction r with
 |zero=>funext i;exact Fin.elim0 i
 |succ r ih=>
   change prepend (xs 0) (prefixTuple r k (fun i=>(joinTuple r k (fun i=>xs i.succ) ys) i))=xs
   rw[ih]
   funext i;refine Fin.cases ?_ (fun i=>?_) i <;> rfl
theorem suffix_join {X:Type}(r k:Nat)(xs:Fin r→X)(ys:Fin k→X):suffixTuple r k (joinTuple r k xs ys)=ys:=by
 induction r with
 |zero=>rfl
 |succ r ih=>exact ih _
theorem join_prefix_suffix {X:Type}(r k:Nat)(xs:Fin (k+r)→X):
 joinTuple r k (prefixTuple r k xs) (suffixTuple r k xs)=xs:=by
 induction r with
 |zero=>rfl
 |succ r ih=>
   change prepend (xs 0) (joinTuple r k (prefixTuple r k (fun i=>xs i.succ)) (suffixTuple r k (fun i=>xs i.succ)))=xs
   rw[ih]
   funext i;refine Fin.cases ?_ (fun i=>?_) i <;> rfl
theorem run_join {S X:Type}(ins:S→X→S)(r k:Nat)(s:S)(xs:Fin r→X)(ys:Fin k→X):
 runTuple ins (k+r) s (joinTuple r k xs ys)=runTuple ins k (runTuple ins r s xs) ys:=by
 induction r generalizing s with
 |zero=>rfl
 |succ r ih=>exact ih (ins s (xs 0)) (fun i=>xs i.succ)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finite_tuple_nested {m:Nat}(p:Fin m→K)(r k:Nat)(F:(Fin (k+r)→Fin m)→K):
 finiteTupleAverage p (k+r) F=finiteTupleAverage p r (fun xs=>finiteTupleAverage p k (fun ys=>F (joinTuple r k xs ys))):=by
 induction r with
 |zero=>rfl
 |succ r ih=>
   change sumV (fun i=>p i*finiteTupleAverage p (k+r) (fun zs=>F (prepend i zs)))=
     sumV (fun i=>p i*finiteTupleAverage p r (fun xs=>finiteTupleAverage p k (fun ys=>F (joinTuple (r+1) k (prepend i xs) ys))))
   congr 1;funext i
   rw[ih]
   rfl
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tuple_nested {X:Type}(P:Expectation X K)(r k:Nat)(F:(Fin (k+r)→X)→K):
 tupleAverage P (k+r) F=tupleAverage P r (fun xs=>tupleAverage P k (fun ys=>F (joinTuple r k xs ys))):=by
 induction r with
 |zero=>rfl
 |succ r ih=>
   change P.E (fun i=>tupleAverage P (k+r) (fun zs=>F (prepend i zs)))=
     P.E (fun i=>tupleAverage P r (fun xs=>tupleAverage P k (fun ys=>F (joinTuple (r+1) k (prepend i xs) ys))))
   congr 1;funext i
   rw[ih]
   rfl
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finite_nested_growth_exact {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(s:S)(G:S→K)(r k:Nat):
 finiteTupleAverage p (k+r) (fun xs=>(G (runTuple ins (k+r) s xs)-G (runTuple ins r s (prefixTuple r k xs)))*(G (runTuple ins (k+r) s xs)-G (runTuple ins r s (prefixTuple r k xs))))=
 iterStep (markStep p ins) r (fun S=>iterStep (markStep p ins) k (fun T=>(G T-G S)*(G T-G S)) S) s:=by
 rw[finite_tuple_nested]
 have he:∀xs:Fin r→Fin m,(fun ys:Fin k→Fin m=>(G (runTuple ins (k+r) s (joinTuple r k xs ys))-G (runTuple ins r s (prefixTuple r k (joinTuple r k xs ys))))*(G (runTuple ins (k+r) s (joinTuple r k xs ys))-G (runTuple ins r s (prefixTuple r k (joinTuple r k xs ys)))))=
   (fun ys=>(G (runTuple ins k (runTuple ins r s xs) ys)-G (runTuple ins r s xs))*(G (runTuple ins k (runTuple ins r s xs) ys)-G (runTuple ins r s xs))):=by
   intro xs;funext ys;rw[prefix_join,run_join]
 have hf:(fun xs:Fin r→Fin m=>finiteTupleAverage p k (fun ys=>(G (runTuple ins (k+r) s (joinTuple r k xs ys))-G (runTuple ins r s (prefixTuple r k (joinTuple r k xs ys))))*(G (runTuple ins (k+r) s (joinTuple r k xs ys))-G (runTuple ins r s (prefixTuple r k (joinTuple r k xs ys))))))=
   (fun xs=>iterStep (markStep p ins) k (fun T=>(G T-G (runTuple ins r s xs))*(G T-G (runTuple ins r s xs))) (runTuple ins r s xs)):=by
   funext xs;rw[he xs]
   exact finite_tuple_run p ins k (runTuple ins r s xs) (fun T=>(G T-G (runTuple ins r s xs))*(G T-G (runTuple ins r s xs)))
 rw[hf]
 exact finite_tuple_run p ins r s (fun S=>iterStep (markStep p ins) k (fun T=>(G T-G S)*(G T-G S)) S)
theorem prefix_map {X Y:Type}(q:X→Y)(r k:Nat)(xs:Fin (k+r)→X):
 prefixTuple r k (fun i=>q (xs i))=(fun i=>q (prefixTuple r k xs i)):=by
 induction r with
 |zero=>funext i;exact Fin.elim0 i
 |succ r ih=>
   change prepend (q (xs 0)) (prefixTuple r k (fun i=>q (xs i.succ)))=(fun i=>q (prepend (xs 0) (prefixTuple r k (fun i=>xs i.succ)) i))
   rw[ih,prepend_map]
end R141NestedSamples
#print axioms R141NestedSamples.finite_nested_growth_exact

