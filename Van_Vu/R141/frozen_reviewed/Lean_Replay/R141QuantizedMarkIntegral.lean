import R141PoissonFiniteLimitTransfer
namespace R141QuantizedMarks
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141Admissible R141L2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def fiberInd {X:Type}{m:Nat}(q:X→Fin m)(i:Fin m)(x:X):K:=open Classical in if q x=i then 1 else 0
theorem fiberInd_nonneg {X:Type}{m:Nat}(q:X→Fin m)(i:Fin m)(x:X):0≤fiberInd (K:=K) q i x:=by unfold fiberInd;split <;> grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finite_delta_sum {m:Nat}(i:Fin m)(v:Fin m→K):
 R141Polar.sumV (fun j=>if j=i then v j else 0)=v i:=by
 induction m with
 |zero=>exact Fin.elim0 i
 |succ n ih=>
   simp only[R141Polar.sumV]
   refine Fin.lastCases (motive:=fun i=>R141Polar.sumV (fun j:Fin n=>if j.castSucc=i then v j.castSucc else 0)+(if Fin.last n=i then v (Fin.last n) else 0)=v i) ?_ ?_ i
   · have hh:(fun j:Fin n=>if j.castSucc=Fin.last n then v j.castSucc else 0)=(fun _=>0):=by
       funext j;rw[if_neg (by intro h;have h':=congrArg Fin.val h; simp at h';have hj:=j.isLt;omega)]
     rw[hh,R141Packing.sum_zero,if_pos rfl];grind
   · intro j
     have hl:Fin.last n≠j.castSucc:=by intro h;have h':=congrArg Fin.val h; simp at h';have hj:=j.isLt;omega
     rw[if_neg hl]
     have he:(fun k:Fin n=>if k.castSucc=j.castSucc then v k.castSucc else 0)=(fun k=>if k=j then v k.castSucc else 0):=by
       funext k
       by_cases hk:k=j
       · subst k;rw[if_pos rfl,if_pos rfl]
       · rw[if_neg (fun h=>hk (Fin.castSucc_inj.mp h)),if_neg hk]
     rw[he,ih j (fun k=>v k.castSucc)]
     grind
noncomputable def pushWeight {X:Type}{m:Nat}(P:Expectation X K)(q:X→Fin m)(i:Fin m):K:=P.E (fiberInd q i)
theorem push_weight_nonneg {X:Type}{m:Nat}(P:Expectation X K)(q:X→Fin m)(hQ:∀i,P.valid (fiberInd q i)):
 ∀i,0≤pushWeight P q i:=by
 intro i
 have h:=P.monotone (fun _=>0) _ (P.const 0) (hQ i) (fiberInd_nonneg q i)
 rw[E_const P] at h;exact h
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem push_weights_sum {X:Type}{m:Nat}(P:Expectation X K)(q:X→Fin m)(hQ:∀i,P.valid (fiberInd q i)):
 R141Polar.sumV (pushWeight P q)=1:=by
 have h:=expectation_finite_sum P (fiberInd q) hQ
 have he:(fun x=>R141Polar.sumV (fun i=>fiberInd (K:=K) q i x))=(fun _=>1):=by
   funext x
   have hh:(fun i=>fiberInd (K:=K) q i x)=(fun i=>if i=q x then 1 else 0):=by
     funext i;unfold fiberInd
     by_cases h:i=q x
     · rw[if_pos h.symm,if_pos h]
     · rw[if_neg (fun h'=>h h'.symm),if_neg h]
   rw[hh]
   exact finite_delta_sum (q x) (fun _=>1)
 rw[he,E_const P] at h
 exact h.symm
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pushforward_exact {X:Type}{m:Nat}(P:Expectation X K)(q:X→Fin m)(hQ:∀i,P.valid (fiberInd q i))(f:Fin m→K):
 P.valid (fun x=>f (q x))∧P.E (fun x=>f (q x))=R141Polar.sumV (fun i=>pushWeight P q i*f i):=by
 let F:=fun i x=>f i*fiberInd (K:=K) q i x
 have hF:∀i,P.valid (F i):=fun i=>P.scale _ _ (hQ i)
 have he:(fun x=>R141Polar.sumV (fun i=>F i x))=(fun x=>f (q x)):=by
   funext x
   have hh:(fun i=>F i x)=(fun i=>if i=q x then f i else 0):=by
     funext i;unfold F fiberInd
     by_cases h:i=q x
     · rw[if_pos h.symm,if_pos h];grind
     · rw[if_neg (fun h'=>h h'.symm),if_neg h];grind
   rw[hh,finite_delta_sum]
 have hv:=finite_sum_valid P.toDomain F hF
 rw[he] at hv
 have h:=expectation_finite_sum P F hF
 rw[he] at h
 refine ⟨hv,?_⟩
 rw[h];congr 1;funext i
 unfold F pushWeight
 rw[P.linear_scale _ _ (hQ i)];grind
end R141QuantizedMarks
#print axioms R141QuantizedMarks.pushforward_exact
namespace R141QuantizedMarks
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141Admissible R141L2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def prepend {X:Type}{n:Nat}(x:X)(xs:Fin n→X):Fin (n+1)→X:=Fin.cases x xs
def tupleAverage {X:Type}(P:Expectation X K):(n:Nat)→((Fin n→X)→K)→K
 |0,f=>f Fin.elim0
 |n+1,f=>P.E (fun x=>tupleAverage P n (fun xs=>f (prepend x xs)))
def tupleAdmissible {X:Type}(P:Expectation X K):(n:Nat)→((Fin n→X)→K)→Prop
 |0,_=>True
 |n+1,f=>(∀x,tupleAdmissible P n (fun xs=>f (prepend x xs)))∧
   P.valid (fun x=>tupleAverage P n (fun xs=>f (prepend x xs)))
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tuple_const {X:Type}(P:Expectation X K)(n:Nat)(c:K):
 tupleAdmissible P n (fun _=>c)∧tupleAverage P n (fun _=>c)=c:=by
 induction n with
 |zero=>exact ⟨trivial,rfl⟩
 |succ n ih=>
   have he:(fun x:X=>tupleAverage P n (fun _=>c))=(fun _=>c):=funext (fun _=>ih.2)
   constructor
   · change (∀x:X,tupleAdmissible P n (fun _=>c))∧P.valid (fun _=>tupleAverage P n (fun _=>c))
     exact ⟨fun _=>ih.1,by rw[he];exact P.const c⟩
   · change P.E (fun _=>tupleAverage P n (fun _=>c))=c
     rw[he,E_const P]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tuple_shift_const {X:Type}(P:Expectation X K)(n:Nat)(f:(Fin n→X)→K)(hf:tupleAdmissible P n f)(c:K):
 tupleAdmissible P n (fun xs=>f xs+c)∧tupleAverage P n (fun xs=>f xs+c)=tupleAverage P n f+c:=by
 induction n with
 |zero=>exact ⟨trivial,rfl⟩
 |succ n ih=>
   have h1:∀x,tupleAdmissible P n (fun xs=>f (prepend x xs)):=hf.1
   have h2:P.valid (fun x=>tupleAverage P n (fun xs=>f (prepend x xs))):=hf.2
   have h3:=fun x=>ih (fun xs=>f (prepend x xs)) (h1 x)
   have he:(fun x=>tupleAverage P n (fun xs=>f (prepend x xs)+c))=(fun x=>tupleAverage P n (fun xs=>f (prepend x xs))+c):=funext (fun x=>(h3 x).2)
   constructor
   · change (∀x,tupleAdmissible P n (fun xs=>f (prepend x xs)+c))∧P.valid (fun x=>tupleAverage P n (fun xs=>f (prepend x xs)+c))
     exact ⟨fun x=>(h3 x).1,by rw[he];exact P.add _ _ h2 (P.const c)⟩
   · change P.E (fun x=>tupleAverage P n (fun xs=>f (prepend x xs)+c))=P.E (fun x=>tupleAverage P n (fun xs=>f (prepend x xs)))+c
     rw[he,P.linear_add _ _ h2 (P.const c),E_const P]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tuple_mono {X:Type}(P:Expectation X K)(n:Nat)(f g:(Fin n→X)→K)(hf:tupleAdmissible P n f)(hg:tupleAdmissible P n g)(h:∀xs,f xs≤g xs):
 tupleAverage P n f≤tupleAverage P n g:=by
 induction n with
 |zero=>exact h Fin.elim0
 |succ n ih=>
   change P.E (fun x=>tupleAverage P n (fun xs=>f (prepend x xs)))≤P.E (fun x=>tupleAverage P n (fun xs=>g (prepend x xs)))
   exact P.monotone _ _ hf.2 hg.2 (fun x=>ih _ _ (hf.1 x) (hg.1 x) (fun xs=>h (prepend x xs)))
theorem tuple_diff_bound {X:Type}(P:Expectation X K)(n:Nat)(f g:(Fin n→X)→K)(hf:tupleAdmissible P n f)(hg:tupleAdmissible P n g)
 (M:K)(h:∀xs,Bound M (f xs-g xs)):Bound M (tupleAverage P n f-tupleAverage P n g):=by
 have hF:=tuple_shift_const P n f hf M
 have hG:=tuple_shift_const P n g hg M
 have h1:=tuple_mono P n f (fun xs=>g xs+M) hf hG.1 (fun xs=>by have h0:=h xs;unfold Bound at h0;grind)
 have h2:=tuple_mono P n g (fun xs=>f xs+M) hg hF.1 (fun xs=>by have h0:=h xs;unfold Bound at h0;grind)
 rw[hG.2] at h1;rw[hF.2] at h2
 unfold Bound;grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tuple_average_bound {X:Type}(P:Expectation X K)(n:Nat)(f:(Fin n→X)→K)(hf:tupleAdmissible P n f)(M:K)(h:∀xs,bounded M (f xs)):
 bounded M (tupleAverage P n f):=by
 have hL:=tuple_const P n (-M)
 have hH:=tuple_const P n M
 have h1:=tuple_mono P n (fun _=> -M) f hL.1 hf (fun xs=>(h xs).1)
 have h2:=tuple_mono P n f (fun _=>M) hf hH.1 (fun xs=>(h xs).2)
 rw[hL.2] at h1;rw[hH.2] at h2
 exact ⟨h1,h2⟩
def finiteTupleAverage {m:Nat}(p:Fin m→K):(n:Nat)→((Fin n→Fin m)→K)→K
 |0,f=>f Fin.elim0
 |n+1,f=>R141Polar.sumV (fun i=>p i*finiteTupleAverage p n (fun xs=>f (prepend i xs)))
theorem prepend_map {X Y:Type}{n:Nat}(q:X→Y)(x:X)(xs:Fin n→X):
 (fun i=>q (prepend x xs i))=prepend (q x) (fun i=>q (xs i)):=by
 funext i
 refine Fin.cases (motive:=fun i=>q (prepend x xs i)=prepend (q x) (fun i=>q (xs i)) i) ?_ ?_ i
 · rfl
 · intro j;rfl
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem quantized_tuple_exact {X:Type}{m:Nat}(P:Expectation X K)(q:X→Fin m)(hQ:∀i,P.valid (fiberInd q i))(n:Nat)(f:(Fin n→Fin m)→K):
 tupleAdmissible P n (fun xs=>f (fun i=>q (xs i)))∧
 tupleAverage P n (fun xs=>f (fun i=>q (xs i)))=finiteTupleAverage (pushWeight P q) n f:=by
 induction n with
 |zero=>
   constructor
   · trivial
   · change f (fun i:Fin 0=>q (Fin.elim0 i))=f Fin.elim0
     congr 1;funext i;exact Fin.elim0 i
 |succ n ih=>
   let g:=fun i (xs:Fin n→Fin m)=>f (prepend i xs)
   have h:=fun i=>ih (g i)
   have he:∀x:X,(fun xs:Fin n→X=>f (fun i=>q (prepend x xs i)))=(fun xs=>g (q x) (fun i=>q (xs i))):=by
     intro x;funext xs;unfold g;rw[prepend_map]
   have hOut:(fun x:X=>tupleAverage P n (fun xs=>f (fun i=>q (prepend x xs i))))=
      (fun x=>finiteTupleAverage (pushWeight P q) n (g (q x))):=by
     funext x;rw[he x];exact (h (q x)).2
   have hPF:=pushforward_exact P q hQ (fun i=>finiteTupleAverage (pushWeight P q) n (g i))
   constructor
   · change (∀x,tupleAdmissible P n (fun xs=>f (fun i=>q (prepend x xs i))))∧
       P.valid (fun x=>tupleAverage P n (fun xs=>f (fun i=>q (prepend x xs i))))
     exact ⟨fun x=>by rw[he x];exact (h (q x)).1,by rw[hOut];exact hPF.1⟩
   · change P.E (fun x=>tupleAverage P n (fun xs=>f (fun i=>q (prepend x xs i))))=R141Polar.sumV (fun i=>pushWeight P q i*finiteTupleAverage (pushWeight P q) n (g i))
     rw[hOut];exact hPF.2
end R141QuantizedMarks
#print axioms R141QuantizedMarks.tuple_diff_bound
#print axioms R141QuantizedMarks.quantized_tuple_exact
namespace R141QuantizedMarks
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141Admissible R141L2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def runTuple {S X:Type}(ins:S→X→S):(n:Nat)→S→(Fin n→X)→S
 |0,s,_=>s
 |n+1,s,xs=>runTuple ins n (ins s (xs 0)) (fun i=>xs i.succ)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finite_tuple_run {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(n:Nat)(s:S)(F:S→K):
 finiteTupleAverage p n (fun xs=>F (runTuple ins n s xs))=iterStep (markStep p ins) n F s:=by
 induction n generalizing s with
 |zero=>rfl
 |succ n ih=>
   unfold finiteTupleAverage
   change R141Polar.sumV (fun i=>p i*finiteTupleAverage p n (fun xs=>F (runTuple ins (n+1) s (prepend i xs))))=
       markStep p ins (iterStep (markStep p ins) n F) s
   unfold markStep
   congr 1;funext i
   have he:(fun xs:Fin n→Fin m=>F (runTuple ins (n+1) s (prepend i xs)))=
      (fun xs=>F (runTuple ins n (ins s i) xs)):=by
     funext xs
     rfl
   rw[he,ih (ins s i)]
   rfl
theorem runTuple_map {S X Y:Type}(ins:S→Y→S)(r:X→Y)(n:Nat)(s:S)(xs:Fin n→X):
 runTuple (fun z i=>ins z (r i)) n s xs=runTuple ins n s (fun i=>r (xs i)):=by
 induction n generalizing s with
 |zero=>rfl
 |succ n ih=>
   change runTuple (fun z i=>ins z (r i)) n (ins s (r (xs 0))) (fun i=>xs i.succ)=
       runTuple ins n (ins s (r (xs 0))) (fun i=>r (xs i.succ))
   exact ih _ _
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem quantized_run_integral {S X:Type}{m:Nat}(P:Expectation X K)(q:X→Fin m)(r:Fin m→X)
 (hQ:∀i,P.valid (fiberInd q i))(ins:S→X→S)(n:Nat)(s:S)(F:S→K):
 tupleAdmissible P n (fun xs=>F (runTuple ins n s (fun i=>r (q (xs i)))))∧
 tupleAverage P n (fun xs=>F (runTuple ins n s (fun i=>r (q (xs i)))))=
 iterStep (markStep (pushWeight P q) (fun z i=>ins z (r i))) n F s:=by
 let f:=fun xs:Fin n→Fin m=>F (runTuple (fun z i=>ins z (r i)) n s xs)
 have h:=quantized_tuple_exact P q hQ n f
 have he:(fun xs:Fin n→X=>f (fun i=>q (xs i)))=(fun xs=>F (runTuple ins n s (fun i=>r (q (xs i))))):=by
   funext xs;unfold f;rw[runTuple_map]
 rw[he] at h
 exact ⟨h.1,h.2.trans (finite_tuple_run (pushWeight P q) (fun z i=>ins z (r i)) n s F)⟩
theorem quantized_poisson_convergence {S X:Type}(sup:SupExists (K:=K))(P:Expectation X K)(ins:S→X→S)(s:S)
 (m:Nat→Nat)(q:(n:Nat)→X→Fin (m n))(r:(n:Nat)→Fin (m n)→X)
 (hQ:∀n i,P.valid (fiberInd (q n) i))(L M:K)(hL:0≤L)(hM:0≤M)
 (F:S→K)(Fapprox:Nat→S→K)(hF:∀z,bounded M (F z))(hFA:∀n z,bounded M (Fapprox n z))
 (hAdmissible:∀k,tupleAdmissible P k (fun xs=>F (runTuple ins k s xs)))
 (hUniform:∀k eps,0<eps→∃N:Nat,∀n,N≤n→∀xs:Fin k→X,
   Bound eps (Fapprox n (runTuple ins k s (fun i=>r n (q n (xs i))))-F (runTuple ins k s xs))):
 Conv (fun n=>markedSingle sup (pushWeight P (q n)) (fun z i=>ins z (r n i)) s L (Fapprox n))
      (PoissonExpectation sup L (fun k=>tupleAverage P k (fun xs=>F (runTuple ins k s xs)))):=by
 apply finite_mark_expectations_converge sup m (fun n=>pushWeight P (q n)) (fun n z i=>ins z (r n i)) s L M hL hM
   (fun n=>push_weights_sum P (q n) (hQ n)) (fun n=>push_weight_nonneg P (q n) (hQ n)) Fapprox hFA
 · intro k
   exact tuple_average_bound P k _ (hAdmissible k) M (fun xs=>hF (runTuple ins k s xs))
 · intro k eps he
   obtain ⟨N,hN⟩:=hUniform k eps he
   refine ⟨N,?_⟩
   intro n hn
   obtain ⟨ha,hEq⟩:=quantized_run_integral P (q n) (r n) (hQ n) ins k s (Fapprox n)
   change Bound eps (iterStep (markStep (pushWeight P (q n)) (fun z i=>ins z (r n i))) k (Fapprox n) s-tupleAverage P k (fun xs=>F (runTuple ins k s xs)))
   rw[←hEq]
   exact tuple_diff_bound P k _ _ ha (hAdmissible k) eps (hN n hn)
theorem quantized_normal_bound_limit {S X:Type}(sup:SupExists (K:=K))(P:Expectation X K)(ins:S→X→S)(s:S)
 (m:Nat→Nat)(q:(n:Nat)→X→Fin (m n))(r:(n:Nat)→Fin (m n)→X)
 (hQ:∀n i,P.valid (fiberInd (q n) i))(L M:K)(hL:0≤L)(hM:0≤M)
 (F:S→K)(Fapprox:Nat→S→K)(hF:∀z,bounded M (F z))(hFA:∀n z,bounded M (Fapprox n z))
 (hAdmissible:∀k,tupleAdmissible P k (fun xs=>F (runTuple ins k s xs)))
 (hUniform:∀k eps,0<eps→∃N:Nat,∀n,N≤n→∀xs:Fin k→X,
   Bound eps (Fapprox n (runTuple ins k s (fun i=>r n (q n (xs i))))-F (runTuple ins k s xs)))
 (budget:Nat→K)(B target:K)(hBudget:Conv budget B)
 (hFinite:∀n,Bound (budget n) (markedSingle sup (pushWeight P (q n)) (fun z i=>ins z (r n i)) s L (Fapprox n)-target)):
 Bound B (PoissonExpectation sup L (fun k=>tupleAverage P k (fun xs=>F (runTuple ins k s xs)))-target):=by
 have h:=quantized_poisson_convergence sup P ins s m q r hQ L M hL hM F Fapprox hF hFA hAdmissible hUniform
 have hE:=conv_sub _ _ _ _ h (conv_const target)
 exact ⟨conv_le (fun n=> -budget n) _ _ _ (conv_neg _ _ hBudget) hE (fun n=>(hFinite n).1),
   conv_le _ budget _ _ hE hBudget (fun n=>(hFinite n).2)⟩
end R141QuantizedMarks
#print axioms R141QuantizedMarks.quantized_run_integral
#print axioms R141QuantizedMarks.quantized_poisson_convergence
#print axioms R141QuantizedMarks.quantized_normal_bound_limit
