import R141HullQuantization
namespace R141CapSignatureQuantization
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked R141QuantizedMarks R141HullContinuity SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def splitQuant {X:Type}{m:Nat}(q:X→Fin m)(E:X→Prop)(x:X):Fin (m+m):=open Classical in
 ⟨if E x then (q x).val else m+(q x).val,by have h:=(q x).isLt;split <;> omega⟩
theorem split_quant_same {X:Type}{m:Nat}(q:X→Fin m)(E:X→Prop)(x y:X):
 splitQuant q E x=splitQuant q E y↔q x=q y∧(E x↔E y):=by
 classical
 constructor
 · intro h
   have he:=congrArg Fin.val h
   change (if E x then (q x).val else m+(q x).val)=(if E y then (q y).val else m+(q y).val) at he
   have hx:=(q x).isLt
   have hy:=(q y).isLt
   by_cases ex:E x <;> by_cases ey:E y
   · rw[if_pos ex,if_pos ey] at he;exact ⟨Fin.ext he,by grind⟩
   · rw[if_pos ex,if_neg ey] at he;omega
   · rw[if_neg ex,if_pos ey] at he;omega
   · rw[if_neg ex,if_neg ey] at he;exact ⟨Fin.ext (by omega),by grind⟩
 · rintro ⟨he,hE⟩
   apply Fin.ext
   change (if E x then (q x).val else m+(q x).val)=(if E y then (q y).val else m+(q y).val)
   by_cases hx:E x
   · rw[if_pos hx,if_pos (hE.mp hx),he]
   · rw[if_neg hx,if_neg (fun hy=>hx (hE.mpr hy)),he]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem split_quant_fibers {X:Type}{m:Nat}(q:X→Fin m)(E:X→Prop)(P:Expectation X K)
 (hq:∀i,P.valid (fiberInd q i))(hE:P.valid (indicator E)):
 ∀i,P.valid (fiberInd (splitQuant q E) i):=by
 classical
 intro i
 by_cases hi:i.val<m
 · let j:Fin m:=⟨i.val,hi⟩
   have he:∀x,splitQuant q E x=i↔q x=j∧E x:=by
     intro x
     constructor
     · intro h
       have h':=congrArg Fin.val h
       change (if E x then (q x).val else m+(q x).val)=i.val at h'
       by_cases hx:E x
       · rw[if_pos hx] at h';exact ⟨Fin.ext h',hx⟩
       · rw[if_neg hx] at h';omega
     · rintro ⟨h,hx⟩
       apply Fin.ext
       change (if E x then (q x).val else m+(q x).val)=i.val
       rw[if_pos hx,h]
   have hf:fiberInd (K:=K) (splitQuant q E) i=(fun x=>fiberInd (K:=K) q j x*indicator E x):=by
     funext x;unfold fiberInd indicator
     by_cases h:q x=j <;> by_cases hx:E x
     · rw[if_pos ((he x).mpr ⟨h,hx⟩),if_pos h,if_pos hx];grind
     · rw[if_neg (fun h'=>hx ((he x).mp h').2),if_pos h,if_neg hx];grind
     · rw[if_neg (fun h'=>h ((he x).mp h').1),if_neg h,if_pos hx];grind
     · rw[if_neg (fun h'=>h ((he x).mp h').1),if_neg h,if_neg hx];grind
   rw[hf]
   exact P.mul _ _ (hq j) hE
 · have hi':i.val-m<m:=by have h:=i.isLt;omega
   let j:Fin m:=⟨i.val-m,hi'⟩
   have he:∀x,splitQuant q E x=i↔q x=j∧¬E x:=by
     intro x
     constructor
     · intro h
       have h':=congrArg Fin.val h
       change (if E x then (q x).val else m+(q x).val)=i.val at h'
       by_cases hx:E x
       · rw[if_pos hx] at h';have hq:=(q x).isLt;omega
       · rw[if_neg hx] at h';exact ⟨Fin.ext (show (q x).val=i.val-m by omega),hx⟩
     · rintro ⟨h,hx⟩
       apply Fin.ext
       change (if E x then (q x).val else m+(q x).val)=i.val
       rw[if_neg hx,h]
       change m+(i.val-m)=i.val
       omega
   have hf:fiberInd (K:=K) (splitQuant q E) i=(fun x=>fiberInd (K:=K) q j x*(1-indicator E x)):=
     funext (fun x=>by
       unfold fiberInd indicator
       by_cases h:q x=j <;> by_cases hx:E x
       · rw[if_neg (fun h'=>((he x).mp h').2 hx),if_pos h,if_pos hx];grind
       · rw[if_pos ((he x).mpr ⟨h,hx⟩),if_pos h,if_neg hx];grind
       · rw[if_neg (fun h'=>h ((he x).mp h').1),if_neg h,if_pos hx];grind
       · rw[if_neg (fun h'=>h ((he x).mp h').1),if_neg h,if_neg hx];grind)
   rw[hf]
   exact P.mul _ _ (hq j) (domain_sub P.toDomain _ _ (P.const 1) hE)
def refinedSize (m:Nat):Nat→Nat
 |0=>m
 |k+1=>refinedSize m k+refinedSize m k
noncomputable def refineQuant {X:Type}{m:Nat}(q:X→Fin m):(k:Nat)→(Fin k→X→Prop)→X→Fin (refinedSize m k)
 |0,_=>q
 |k+1,E=>splitQuant (refineQuant q k (fun i=>E i.castSucc)) (E (Fin.last k))
theorem refine_quant_same {X:Type}{m:Nat}(q:X→Fin m)(k:Nat)(E:Fin k→X→Prop)(x y:X):
 refineQuant q k E x=refineQuant q k E y↔q x=q y∧∀i,E i x↔E i y:=by
 induction k with
 |zero=>constructor;intro h;exact ⟨h,fun i=>Fin.elim0 i⟩;intro h;exact h.1
 |succ k ih=>
   change splitQuant (refineQuant q k (fun i=>E i.castSucc)) (E (Fin.last k)) x=
     splitQuant (refineQuant q k (fun i=>E i.castSucc)) (E (Fin.last k)) y↔_
   rw[split_quant_same,ih]
   constructor
   · rintro ⟨⟨hQ,hE⟩,hLast⟩
     refine ⟨hQ,?_⟩
     intro i
     refine Fin.lastCases (motive:=fun i=>E i x↔E i y) hLast hE i
   · rintro ⟨hQ,hE⟩
     exact ⟨⟨hQ,fun i=>hE i.castSucc⟩,hE (Fin.last k)⟩
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem refine_quant_valid {X:Type}{m:Nat}(q:X→Fin m)(k:Nat)(E:Fin k→X→Prop)(P:Expectation X K)
 (hq:∀i,P.valid (fiberInd q i))(hE:∀i,P.valid (indicator (E i))):
 ∀i,P.valid (fiberInd (refineQuant q k E) i):=by
 induction k with
 |zero=>exact hq
 |succ k ih=>
   exact split_quant_fibers (refineQuant q k (fun i=>E i.castSucc)) (E (Fin.last k)) P
     (ih (fun i=>E i.castSucc) (fun i=>hE i.castSucc)) (hE (Fin.last k))
end R141CapSignatureQuantization
#print axioms R141CapSignatureQuantization.refine_quant_same
#print axioms R141CapSignatureQuantization.refine_quant_valid
namespace R141CapSignatureQuantization
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked R141QuantizedMarks R141HullContinuity SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def atomRepresentative {X:Type}{m:Nat}(q:X→Fin m)(default:X)(i:Fin m):X:=open Classical in
 if h:∃x,q x=i then Classical.choose h else default
theorem atom_representative_same {X:Type}{m:Nat}(q:X→Fin m)(default x:X):
 q (atomRepresentative q default (q x))=q x:=by
 unfold atomRepresentative
 rw[dif_pos ⟨x,rfl⟩]
 exact Classical.choose_spec (show ∃y,q y=q x from ⟨x,rfl⟩)
theorem coord_near_add {d:Nat}(e f:K)(x y z:V (K:=K) d)(hxy:CoordNear e x y)(hyz:CoordNear f y z):
 CoordNear (e+f) x z:=by
 intro i
 have h1:=hxy i
 have h2:=hyz i
 unfold Bound at *
 grind
theorem refined_mark_quantizer {X:Type}{d m k:Nat}(P:Expectation X K)(x0:X)
 (embed:X→V (K:=K) d)(q:X→Fin m)(center:Fin m→X)(e:K)
 (hNear:∀x,CoordNear e (embed x) (embed (center (q x))))
 (E:Fin k→X→Prop)(hQ:∀i,P.valid (fiberInd q i))(hE:∀i,P.valid (indicator (E i))):
 ∃r:Fin (refinedSize m k)→X,
 (∀i,P.valid (fiberInd (refineQuant q k E) i))∧
 (∀x,CoordNear (e+e) (embed x) (embed (r (refineQuant q k E x))))∧
 (∀x,q (r (refineQuant q k E x))=q x)∧
 (∀x i,E i (r (refineQuant q k E x))↔E i x):=by
 let Q:=refineQuant q k E
 let r:=atomRepresentative Q x0
 have hSame:∀x,q (r (Q x))=q x∧∀i,E i (r (Q x))↔E i x:=fun x=>
   (refine_quant_same q k E (r (Q x)) x).mp (atom_representative_same Q x0 x)
 refine ⟨r,refine_quant_valid q k E P hQ hE,?_,fun x=>(hSame x).1,fun x i=>(hSame x).2 i⟩
 intro x
 have h1:=hNear x
 have h2:=hNear (r (Q x))
 rw[(hSame x).1] at h2
 exact coord_near_add e e _ _ _ h1 (near_symm e _ _ h2)
noncomputable def capEnvelope1 {X:Type}{k:Nat}(E:Fin k→X→Prop)(w:Fin k→K)(b:K)(x:X):K:=
 b+R141Polar.sumV (fun i=>w i*indicator (E i) x)
noncomputable def capEnvelope2 {X:Type}{k:Nat}(E:Fin k→X→Prop)(w:Fin k→K)(b:K)(x y:X):K:=
 b+R141Polar.sumV (fun i=>w i*indicator (E i) x*indicator (E i) y)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cap_signature_envelopes {X:Type}{k:Nat}(E:Fin k→X→Prop)(w:Fin k→K)(b:K)(Q:X→X)
 (hSig:∀x i,E i (Q x)↔E i x):
 (∀x,capEnvelope1 E w b (Q x)=capEnvelope1 E w b x)∧
 (∀x y,capEnvelope2 E w b (Q x) (Q y)=capEnvelope2 E w b x y):=by
 have hInd:∀x i,indicator (K:=K) (E i) (Q x)=indicator (E i) x:=by
   intro x i
   by_cases h:E i x
   · rw[ind_eq_one _ _ ((hSig x i).mpr h),ind_eq_one _ _ h]
   · rw[ind_eq_zero _ _ (fun h'=>h ((hSig x i).mp h')),ind_eq_zero _ _ h]
 constructor
 · intro x;unfold capEnvelope1;congr 1;congr 1;funext i;rw[hInd x i]
 · intro x y;unfold capEnvelope2;congr 1;congr 1;funext i;rw[hInd x i,hInd y i]
theorem quantized_cap_envelopes_exact {X:Type}{d m k:Nat}(P:Expectation X K)(x0:X)
 (embed:X→V (K:=K) d)(q:X→Fin m)(center:Fin m→X)(e:K)
 (hNear:∀x,CoordNear e (embed x) (embed (center (q x))))
 (E:Fin k→X→Prop)(hQ:∀i,P.valid (fiberInd q i))(hE:∀i,P.valid (indicator (E i))):
 ∃r:Fin (refinedSize m k)→X,
 (∀i,P.valid (fiberInd (refineQuant q k E) i))∧
 (∀x,CoordNear (e+e) (embed x) (embed (r (refineQuant q k E x))))∧
 (∀(w:Fin k→K)(b:K),(∀x,capEnvelope1 E w b (r (refineQuant q k E x))=capEnvelope1 E w b x)∧
    (∀x y,capEnvelope2 E w b (r (refineQuant q k E x)) (r (refineQuant q k E y))=capEnvelope2 E w b x y)):=by
 obtain ⟨r,hValid,hN,_,hSig⟩:=refined_mark_quantizer P x0 embed q center e hNear E hQ hE
 exact ⟨r,hValid,hN,fun w b=>cap_signature_envelopes E w b _ hSig⟩
end R141CapSignatureQuantization
#print axioms R141CapSignatureQuantization.quantized_cap_envelopes_exact

