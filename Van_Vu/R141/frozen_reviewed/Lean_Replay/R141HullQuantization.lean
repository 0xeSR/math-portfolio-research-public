import R141HullVolumeContinuity
import R141QuantizedMarkIntegral
namespace R141HullContinuity
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked R141QuantizedMarks SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141HullLocalization R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def firstQuantizer {d m:Nat}(A:V (K:=K) d→Prop)(eps:K)(c:Fin m→{x:V (K:=K) d // A x})
 (hNet:∀x:{x:V (K:=K) d // A x},∃i,CoordNear eps x.val (c i).val)(x:{x:V (K:=K) d // A x}):Fin m:=
 Classical.choose (least_fin_witness (fun i=>CoordNear eps x.val (c i).val) (hNet x))
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem first_quantizer_spec {d m:Nat}(A:V (K:=K) d→Prop)(eps:K)(c:Fin m→{x:V (K:=K) d // A x})
 (hNet:∀x:{x:V (K:=K) d // A x},∃i,CoordNear eps x.val (c i).val)(x:{x:V (K:=K) d // A x}):
 CoordNear eps x.val (c (firstQuantizer A eps c hNet x)).val∧
 ∀j,j.val<(firstQuantizer A eps c hNet x).val→¬CoordNear eps x.val (c j).val:=
 Classical.choose_spec (least_fin_witness (fun i=>CoordNear eps x.val (c i).val) (hNet x))
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem first_quantizer_fiber {d m:Nat}(A:V (K:=K) d→Prop)(eps:K)(c:Fin m→{x:V (K:=K) d // A x})
 (hNet:∀x:{x:V (K:=K) d // A x},∃i,CoordNear eps x.val (c i).val)(x:{x:V (K:=K) d // A x})(i:Fin m):
 firstQuantizer A eps c hNet x=i ↔
 CoordNear eps x.val (c i).val∧∀j,j.val<i.val→¬CoordNear eps x.val (c j).val:=by
 let q:=firstQuantizer A eps c hNet x
 have hq:=first_quantizer_spec A eps c hNet x
 change q=i↔_
 constructor
 · intro h;rw[←h];exact hq
 · intro h
   by_cases h1:q.val=i.val
   · exact Fin.ext h1
   · by_cases h2:q.val<i.val
     · exact False.elim (h.2 q h2 hq.1)
     · exact False.elim (hq.2 i (by omega) h.1)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finite_prod_valid {X:Type}(P:Domain X K){m:Nat}(f:Fin m→X→K)(hf:∀i,P.valid (f i)):
 P.valid (fun x=>prodV (fun i=>f i x)):=by
 induction m with
 |zero=>exact P.const 1
 |succ m ih=>exact P.mul _ _ (hf 0) (ih (fun i=>f i.succ) (fun i=>hf i.succ))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem prod_all_one {m:Nat}(f:Fin m→K)(hf:∀i,f i=1):prodV f=1:=by
 induction m with
 |zero=>rfl
 |succ m ih=>simp only[prodV];rw[hf 0,ih _ (fun i=>hf i.succ)];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem prod_one_zero {m:Nat}(f:Fin m→K)(i:Fin m)(h:f i=0):prodV f=0:=by
 induction m with
 |zero=>exact Fin.elim0 i
 |succ m ih=>
   simp only[prodV]
   refine Fin.cases (motive:=fun i=>f i=0→f 0*prodV (fun j:Fin m=>f j.succ)=0) ?_ ?_ i h
   · intro h;rw[h];grind
   · intro j h;rw[ih _ j h];grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem first_quantizer_valid {d m:Nat}(A:V (K:=K) d→Prop)(eps:K)(c:Fin m→{x:V (K:=K) d // A x})
 (hNet:∀x:{x:V (K:=K) d // A x},∃i,CoordNear eps x.val (c i).val)
 (P:Expectation {x:V (K:=K) d // A x} K)
 (hBall:∀i,P.valid (indicator (fun x=>CoordNear eps x.val (c i).val))):
 ∀i,P.valid (fiberInd (firstQuantizer A eps c hNet) i):=by
 classical
 intro i
 let X:Type:={x:V (K:=K) d // A x}
 let H:Fin m→X→K:=fun j (x:X)=>if j.val<i.val then 1-indicator (fun y=>CoordNear eps y.val (c j).val) x else 1
 have hH:∀j,P.valid (H j):=by
   intro j
   by_cases h:j.val<i.val
   · have he:H j=(fun x=>1-indicator (fun y=>CoordNear eps y.val (c j).val) x):=by funext x;unfold H;rw[if_pos h]
     rw[he]
     exact domain_sub P.toDomain _ _ (P.const 1) (hBall j)
   · have he:H j=(fun _=>1):=by funext x;unfold H;rw[if_neg h]
     rw[he];exact P.const 1
 have hProd:=finite_prod_valid P.toDomain H hH
 have hMul:=P.mul _ _ (hBall i) hProd
 have he:fiberInd (firstQuantizer A eps c hNet) i=
      (fun x=>indicator (fun y=>CoordNear eps y.val (c i).val) x*prodV (fun j=>H j x)):=by
   funext x
   by_cases h:i=firstQuantizer A eps c hNet x
   · have hF:=(first_quantizer_fiber A eps c hNet x i).mp h.symm
     have h1:∀j,H j x=1:=by
       intro j
       unfold H
       split
       · next hj=>rw[ind_eq_zero (fun y:X=>CoordNear eps y.val (c j).val) x (hF.2 j hj)];grind
       · rfl
     rw[prod_all_one _ h1,ind_eq_one (fun y:X=>CoordNear eps y.val (c i).val) x hF.1]
     unfold fiberInd;rw[if_pos h.symm];grind
   · unfold fiberInd
     rw[if_neg (fun h'=>h h'.symm)]
     by_cases hNear:CoordNear eps x.val (c i).val
     · have hEarlier:∃j,j.val<i.val∧CoordNear eps x.val (c j).val:=by
         by_cases h':∃j,j.val<i.val∧CoordNear eps x.val (c j).val
         · exact h'
         · exfalso;apply h
           exact ((first_quantizer_fiber A eps c hNet x i).mpr ⟨hNear,fun j hj hp=>h' ⟨j,hj,hp⟩⟩).symm
       obtain ⟨j,hj,hN⟩:=hEarlier
       have hZ:H j x=0:=by unfold H;rw[if_pos hj,ind_eq_one (fun y:X=>CoordNear eps y.val (c j).val) x hN];grind
       rw[prod_one_zero _ j hZ];grind
     · rw[ind_eq_zero (fun y:X=>CoordNear eps y.val (c i).val) x hNear];grind
 rw[he]
 exact hMul
end R141HullContinuity
#print axioms R141HullContinuity.first_quantizer_valid
namespace R141HullContinuity
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked R141QuantizedMarks SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141HullLocalization R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def stateInsert {X:Type}(S:X→Prop)(x:X):X→Prop:=fun y=>S y∨y=x
theorem state_insert_comm {X:Type}(S:X→Prop)(x y:X):
 stateInsert (stateInsert S x) y=stateInsert (stateInsert S y) x:=by
 funext z;apply propext;unfold stateInsert;grind
def physicalState {d:Nat}(A:V (K:=K) d→Prop)(S:{x:V (K:=K) d // A x}→Prop)(y:V (K:=K) d):Prop:=
 ∃x,S x∧x.val=y
theorem runTuple_state {X:Type}(k:Nat)(S:X→Prop)(xs:Fin k→X)(x:X):
 runTuple stateInsert k S xs x↔S x∨∃i,xs i=x:=by
 induction k generalizing S with
 |zero=>constructor;intro h;exact Or.inl h;intro h;rcases h with h|⟨i,_⟩;exact h;exact Fin.elim0 i
 |succ n ih=>
   change runTuple stateInsert n (stateInsert S (xs 0)) (fun i=>xs i.succ) x↔_
   rw[ih]
   constructor
   · intro h
     rcases h with (h|h)|⟨i,h⟩
     · exact Or.inl h
     · exact Or.inr ⟨0,h.symm⟩
     · exact Or.inr ⟨i.succ,h⟩
   · intro h
     rcases h with h|⟨i,h⟩
     · exact Or.inl (Or.inl h)
     · refine Fin.cases (motive:=fun i=>xs i=x→stateInsert S (xs 0) x∨∃j:Fin n,xs j.succ=x) ?_ ?_ i h
       · intro he;exact Or.inl (Or.inr he.symm)
       · intro j he;exact Or.inr ⟨j,he⟩
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem physical_empty_tuple {d:Nat}(A:V (K:=K) d→Prop)(n:Nat)(xs:Fin n→{x:V (K:=K) d // A x}):
 physicalState A (runTuple stateInsert n (fun _=>False) xs)=TupleSet (fun i=>(xs i).val):=by
 funext y;apply propext;constructor
 · intro h
   obtain ⟨x,hx,hy⟩:=h
   have h1:=(runTuple_state n (fun _=>False) xs x).mp hx
   rcases h1 with h'|⟨i,hi⟩
   · exact False.elim h'
   · refine ⟨i,?_⟩
     change (xs i).val=y
     rw[hi,hy]
 · intro h
   obtain ⟨i,hi⟩:=h
   refine ⟨xs i,?_,hi⟩
   exact (runTuple_state n (fun _=>False) xs (xs i)).mpr (Or.inr ⟨i,rfl⟩)
def HullMissed {d:Nat}(R C:K)(model:SliceVolumeModel d K R C)(A:V (K:=K) d→Prop)
 (S:{x:V (K:=K) d // A x}→Prop):K:=1-model.vol (Hull (physicalState A S))
theorem hull_missed_bounds {d:Nat}(R C:K)(model:SliceVolumeModel d K R C)(A:V (K:=K) d→Prop)
 (hCvx:Convex A)(hVol:model.vol A=1)(hZero:model.vol (fun _=>False)=0)(S:{x:V (K:=K) d // A x}→Prop):
 0≤HullMissed R C model A S∧HullMissed R C model A S≤1:=by
 have hSub:∀y,Hull (physicalState A S) y→A y:=by
   intro y hy
   induction hy with
   |base h=>obtain ⟨x,_,rfl⟩:=h;exact x.property
   |@convex x y θ hθ hθ1 hx hy ih1 ih2=>exact hCvx x y θ hθ hθ1 ih1 ih2
 have h1:=model.mono _ A hSub
 have h2:=model.mono (fun _=>False) (Hull (physicalState A S)) (fun _ h=>False.elim h)
 rw[hVol] at h1;rw[hZero] at h2
 unfold HullMissed;grind
theorem missed_tuple_near {d n:Nat}(sup:SupExists (K:=K))(R C:K)(model:SliceVolumeModel d K (R+(d:K)) C)
 (A:V (K:=K) d→Prop)(hA:Box R A)(xs ys:Fin n→{x:V (K:=K) d // A x})(eps:K)(heps:0≤eps)(heps1:eps≤1)
 (hNear:∀i,CoordNear eps (xs i).val (ys i).val):
 Bound (2*eps*C*(d:K))
 (HullMissed (R+(d:K)) C model A (runTuple stateInsert n (fun _=>False) xs)-
  HullMissed (R+(d:K)) C model A (runTuple stateInsert n (fun _=>False) ys)):=by
 unfold HullMissed
 rw[physical_empty_tuple,physical_empty_tuple]
 have h:=hull_volume_lipschitz sup R C model (fun i=>(xs i).val) (fun i=>(ys i).val) eps heps heps1
   (fun i=>hA (xs i).val (xs i).property) (fun i=>hA (ys i).val (ys i).property) hNear
 unfold Bound at *;grind
end R141HullContinuity
#print axioms R141HullContinuity.missed_tuple_near
namespace R141HullContinuity
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked R141QuantizedMarks SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141HullLocalization R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem quantized_hull_expectation_convergence {d:Nat}(sup:SupExists (K:=K))(R C:K)(model:SliceVolumeModel d K (R+(d:K)) C)
 (A:V (K:=K) d→Prop)(hR:0≤R)(hC:0≤C)(hA:Box R A)(hCvx:Convex A)
 (hVol:model.vol A=1)(hZero:model.vol (fun _=>False)=0)
 (P:Expectation {x:V (K:=K) d // A x} K)
 (hBall:∀eps (c:{x:V (K:=K) d // A x}),P.valid (indicator (fun x=>CoordNear eps x.val c.val)))
 (L M H:K)(hL:0≤L)(hM:0≤M)(_hH:0≤H)(test:K→K)
 (hTestBound:∀x,0≤x→x≤1→bounded M (test x))
 (hTestLip:∀x y eps,0≤x→x≤1→0≤y→y≤1→0≤eps→Bound eps (x-y)→Bound (H*eps) (test x-test y))
 (hAdm:∀k,tupleAdmissible P k (fun xs=>test (HullMissed (R+(d:K)) C model A (runTuple stateInsert k (fun _=>False) xs)))):
 ∃m:Nat→Nat,∃r:(n:Nat)→Fin (m n)→{x:V (K:=K) d // A x},∃q:(n:Nat)→{x:V (K:=K) d // A x}→Fin (m n),
 (∀n i,P.valid (fiberInd (q n) i))∧
 (∀n x,CoordNear (((n+1:Nat):K)⁻¹) x.val (r n (q n x)).val)∧
 Conv (fun n=>markedSingle sup (pushWeight P (q n)) (fun z i=>stateInsert z (r n i)) (fun _=>False) L
       (fun S=>test (HullMissed (R+(d:K)) C model A S)))
   (PoissonExpectation sup L (fun k=>tupleAverage P k (fun xs=>test (HullMissed (R+(d:K)) C model A (runTuple stateInsert k (fun _=>False) xs))))):=by
 classical
 let X:Type:={x:V (K:=K) d // A x}
 let e:=fun n:Nat=>((n+1:Nat):K)⁻¹
 have he:∀n,0<e n:=fun n=>Field.IsOrdered.inv_pos_iff.mpr (cast_succ_positive n)
 have he1:∀n,e n≤1:=by
   intro n
   have hn:1≤((n+1:Nat):K):=by have h:=nat_nonnegative (K:=K) n;grind
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hn (Std.le_of_lt (he n))
   have hh:((n+1:Nat):K)*e n=1:=Field.mul_inv_cancel (cast_succ_nonzero n)
   rw[hh] at h;grind
 have hNets:∀n,∃m:Nat,∃c:Fin m→X,∀x:X,∃i,CoordNear (e n) x.val (c i).val:=fun n=>finite_coord_net sup A R (e n) hR (he n) hA
 let m:=fun n=>Classical.choose (hNets n)
 let r:=fun n=>Classical.choose (Classical.choose_spec (hNets n))
 have hNet:∀n (x:X),∃i,CoordNear (e n) x.val (r n i).val:=fun n=>Classical.choose_spec (Classical.choose_spec (hNets n))
 let q:=fun n=>firstQuantizer A (e n) (r n) (hNet n)
 have hQ:∀n i,P.valid (fiberInd (q n) i):=fun n=>first_quantizer_valid A (e n) (r n) (hNet n) P (fun i=>hBall (e n) (r n i))
 have hNear:∀n (x:X),CoordNear (e n) x.val (r n (q n x)).val:=fun n x=>(first_quantizer_spec A (e n) (r n) (hNet n) x).1
 refine ⟨m,r,q,hQ,hNear,?_⟩
 let F:=fun S:X→Prop=>HullMissed (R+(d:K)) C model A S
 let T:=fun S:X→Prop=>test (F S)
 have hF:∀S,0≤F S∧F S≤1:=hull_missed_bounds (R+(d:K)) C model A hCvx hVol hZero
 have hT:∀S,bounded M (T S):=fun S=>hTestBound (F S) (hF S).1 (hF S).2
 let B:=fun n=>H*(2*e n*C*(d:K))
 have hConv:Conv B 0:=by
   have h:=conv_mul (fun _=>H*2*C*(d:K)) e _ _ (conv_const _) (reciprocal_null sup)
   have hEq:(fun n=>H*2*C*(d:K)*e n)=B:=by funext n;unfold B;grind
   have h0:H*2*C*(d:K)*0=0:=by grind
   rwa[hEq,h0] at h
 apply quantized_poisson_convergence sup P stateInsert (fun _=>False) m q r hQ L M hL hM T (fun _=>T) hT (fun _=>hT) hAdm
 intro k eps heps
 obtain ⟨N,hB⟩:=hConv eps heps
 refine ⟨N,?_⟩
 intro n hn xs
 let ys:=fun i=>r n (q n (xs i))
 let S:=runTuple stateInsert k (fun _=>False) xs
 let S':=runTuple stateInsert k (fun _=>False) ys
 have hD:Bound (2*e n*C*(d:K)) (F S'-F S):=
   missed_tuple_near sup R C model A hA ys xs (e n) (Std.le_of_lt (he n)) (he1 n) (fun i=>near_symm _ _ _ (hNear n (xs i)))
 have hD0:0≤2*e n*C*(d:K):=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤2*e n by have h:=he n;grind) hC) (nat_nonnegative d)
 have hTdiff:Bound (B n) (T S'-T S):=hTestLip (F S') (F S) _ (hF S').1 (hF S').2 (hF S).1 (hF S).2 hD0 hD
 have hBn:=hB n hn
 have hle:B n≤eps:=by unfold Bound at hBn;grind
 exact bound_relax _ _ _ hTdiff hle
end R141HullContinuity
#print axioms R141HullContinuity.quantized_hull_expectation_convergence

