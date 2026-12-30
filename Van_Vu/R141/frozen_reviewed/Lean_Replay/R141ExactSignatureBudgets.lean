import R141CapSignatureQuantization
namespace R141CapSignatureQuantization
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked R141QuantizedMarks R141HullContinuity SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem invariant_pushforward {X:Type}{m:Nat}(P:Expectation X K)(q:X→Fin m)(r:Fin m→X)
 (hQ:∀i,P.valid (fiberInd q i))(F:X→K)(hF:∀x,F (r (q x))=F x):
 P.valid F∧P.E F=R141Polar.sumV (fun i=>pushWeight P q i*F (r i)):=by
 have h:=pushforward_exact P q hQ (fun i=>F (r i))
 have he:(fun x=>F (r (q x)))=F:=funext hF
 rwa[he] at h
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem exact_signature_integrated_budgets {X:Type}{m:Nat}(P:Expectation X K)(q:X→Fin m)(r:Fin m→X)
 (hQ:∀i,P.valid (fiberInd q i))(A:X→K)(B:X→X→K)(pow:K→K)
 (hA:∀x,A (r (q x))=A x)
 (hBleft:∀x y,B (r (q x)) y=B x y)
 (hBright:∀x y,B x (r (q y))=B x y):
 P.valid (fun x=>pow (A x))∧
 P.E (fun x=>pow (A x))=R141Polar.sumV (fun i=>pushWeight P q i*pow (A (r i)))∧
 (∀y,P.valid (fun x=>A x*B x y)∧
      P.E (fun x=>A x*B x y)=R141Polar.sumV (fun i=>pushWeight P q i*(A (r i)*B (r i) y)))∧
 P.valid (fun y=>P.E (fun x=>A x*B x y)*P.E (fun x=>A x*B x y))∧
 P.E (fun y=>P.E (fun x=>A x*B x y)*P.E (fun x=>A x*B x y))=
  R141Polar.sumV (fun j=>pushWeight P q j*
    ((R141Polar.sumV (fun i=>pushWeight P q i*(A (r i)*B (r i) (r j))))*
     (R141Polar.sumV (fun i=>pushWeight P q i*(A (r i)*B (r i) (r j)))))):=by
 have hp:=invariant_pushforward P q r hQ (fun x=>pow (A x)) (fun x=>by rw[hA x])
 have hRow:∀y,P.valid (fun x=>A x*B x y)∧
      P.E (fun x=>A x*B x y)=R141Polar.sumV (fun i=>pushWeight P q i*(A (r i)*B (r i) y)):=by
   intro y
   exact invariant_pushforward P q r hQ _ (fun x=>by rw[hA x,hBleft x y])
 let C:=fun y=>P.E (fun x=>A x*B x y)
 have hC:∀y,C (r (q y))=C y:=by
   intro y;unfold C;congr 1;funext x;rw[hBright x y]
 have hSq:=invariant_pushforward P q r hQ (fun y=>C y*C y) (fun y=>by rw[hC y])
 refine ⟨hp.1,hp.2,hRow,hSq.1,?_⟩
 change P.E (fun y=>C y*C y)=_
 rw[hSq.2]
 congr 1;funext j
 unfold C
 rw[(hRow (r j)).2]
theorem finite_signature_row_budget {X:Type}{m:Nat}(P:Expectation X K)(q:X→Fin m)(r:Fin m→X)
 (hQ:∀i,P.valid (fiberInd q i))(A:X→K)(B:X→X→K)
 (hA:∀x,A (r (q x))=A x)(hBleft:∀x y,B (r (q x)) y=B x y)(hBright:∀x y,B x (r (q y))=B x y)
 (hA0:∀x,0≤A x)(hB0:∀x y,0≤B x y)(hBA:∀x y,B x y≤A x):
 R141Polar.sumV (fun j=>pushWeight P q j*
   (secondOrderBudget (pushWeight P q) (fun i=>A (r i)) (fun i j=>B (r i) (r j)) j*
    secondOrderBudget (pushWeight P q) (fun i=>A (r i)) (fun i j=>B (r i) (r j)) j))≤
 9*P.E (fun y=>P.E (fun x=>A x*B x y)*P.E (fun x=>A x*B x y)):=by
 let p:=pushWeight P q
 have hp0:∀i,0≤p i:=push_weight_nonneg P q hQ
 let D:=fun j=>R141Polar.sumV (fun i=>p i*(A (r i)*B (r i) (r j)))
 let Q:=fun j=>secondOrderBudget p (fun i=>A (r i)) (fun i j=>B (r i) (r j)) j
 have hD:∀j,0≤D j:=by
   intro j
   have hh:=R141Packing.sum_le (fun _:Fin m=>(0:K)) (fun i=>p i*(A (r i)*B (r i) (r j)))
      (fun i=>OrderedRing.mul_nonneg (hp0 i) (OrderedRing.mul_nonneg (hA0 _) (hB0 _ _)))
   rw[R141Packing.sum_zero] at hh;exact hh
 have hQ0:∀j,0≤Q j:=fun j=>second_order_budget_nonneg p _ _ hp0 (fun i=>hA0 _) (fun i j=>hB0 _ _) j
 have hLe:∀j,Q j≤3*D j:=by
   intro j
   unfold Q secondOrderBudget D
   rw[←R141Polar.sumV_scale]
   apply R141Packing.sum_le
   intro i
   have h:=OrderedRing.mul_le_mul_of_nonneg_right (hBA (r i) (r j)) (hB0 (r i) (r j))
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show 2*A (r i)*B (r i) (r j)+B (r i) (r j)*B (r i) (r j)≤3*(A (r i)*B (r i) (r j)) by grind) (hp0 i)
   grind
 have hS:=R141Packing.sum_le (fun j=>p j*(Q j*Q j)) (fun j=>9*(p j*(D j*D j))) (fun j=>by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (hLe j) (hQ0 j)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (hLe j) (show 0≤3*D j by have h:=hD j;grind)
   have hq:Q j*Q j≤9*(D j*D j):=by grind
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left hq (hp0 j)
   grind)
 rw[R141Polar.sumV_scale] at hS
 have hE: P.E (fun y=>P.E (fun x=>A x*B x y)*P.E (fun x=>A x*B x y))=R141Polar.sumV (fun j=>p j*(D j*D j)):=
   (exact_signature_integrated_budgets P q r hQ A B id hA hBleft hBright).2.2.2.2
 rw[←hE] at hS
 exact hS
end R141CapSignatureQuantization
#print axioms R141CapSignatureQuantization.exact_signature_integrated_budgets
#print axioms R141CapSignatureQuantization.finite_signature_row_budget

