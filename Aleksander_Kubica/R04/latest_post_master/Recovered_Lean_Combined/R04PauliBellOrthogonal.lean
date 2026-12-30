import R04PauliBellTrace
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R04PauliBellOrthogonal
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04ClassicalSecret R04PauliOperator R04FiniteBessel R04ComplexBessel R04Syndrome R04ErasureRank R04PauliBellTrace
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
local instance : NatCast F := Semiring.natCast
def scaleC (c:F)(z:F×F):F×F:=(c*z.1,c*z.2)
def innerTerm (im:Bool)(z w:F×F):F:=if im then -z.2*w.1+z.1*w.2 else z.1*w.1+z.2*w.2
theorem term_scale (im:Bool)(a b:F)(z w:F×F):
 innerTerm im (scaleC a z) (scaleC b w)=a*b*innerTerm im z w:=by
 cases im <;> unfold innerTerm scaleC <;> simp <;> grind
def errorVec {R:Type}{n:Nat}(u:Label n)(ψ:R×Vec n→F×F)(ax:R×Vec n):F×F:=
 scaleC (signF (dotBit u.2 (vxor ax.2 u.1))) (ψ (ax.1,vxor ax.2 u.1))
def termInner {R:Type}{n:Nat}(L:List R)(im:Bool)(ψ χ:R×Vec n→F×F):F:=
 sumOn (cross L (allStates n)) (fun ax=>innerTerm im (ψ ax) (χ ax))
theorem termInner_re {R:Type}{n:Nat}(L:List R)(ψ χ:R×Vec n→F×F):
 termInner L false ψ χ=realInner (cross L (allStates n)) ψ χ:=rfl
theorem termInner_im {R:Type}{n:Nat}(L:List R)(ψ χ:R×Vec n→F×F):
 termInner L true ψ χ=imagInner (cross L (allStates n)) ψ χ:=rfl
theorem sign_square (b:Bool):signF (F:=F) b*signF b=1:=by cases b <;> unfold signF <;> grind
theorem sign_shift_product {n:Nat}(u v:Label n)(x:Vec n):
 signF (F:=F) (dotBit u.2 x)*signF (dotBit v.2 (vxor x (vxor u.1 v.1)))=
 signF (dotBit u.2 (vxor u.1 v.1))*signF (dotBit (vxor u.2 v.2) (vxor x (vxor u.1 v.1))) :=by
 rw[dotBit_add_left,signF_xor,dotBit_add_right u.2 x (vxor u.1 v.1),signF_xor]
 have h:=sign_square (F:=F) (dotBit u.2 (vxor u.1 v.1))
 grind
theorem term_inner_errors {R:Type}{n:Nat}(L:List R)(im:Bool)(ψ:R×Vec n→F×F)(u v:Label n):
 termInner L im (errorVec u ψ) (errorVec v ψ)=
 signF (dotBit u.2 (vxor u.1 v.1))*termInner L im ψ (errorVec (add u v) ψ):=by
 unfold termInner
 rw[sum_cross,sum_cross,←sumOn_mul_left]
 apply sumOn_congr
 intro a _
 let f:=fun x:Vec n=>innerTerm im (errorVec u ψ (a,x)) (errorVec v ψ (a,x))
 have hp:=supportedVec_translate_perm (fullMask (n:=n)) u.1 (allStates_support u.1)
 have hx:=sumOn_perm _ _ hp f
 rw[sumOn_map] at hx
 change sumOn (allStates n) (f ∘ fun x=>vxor x u.1)=sumOn (allStates n) f at hx
 change sumOn (allStates n) f=_
 rw[←hx,←sumOn_mul_left]
 apply sumOn_congr
 intro x _
 unfold f errorVec
 simp only[Function.comp_apply]
 rw[term_scale]
 change signF (dotBit u.2 (vxor (vxor x u.1) u.1))*signF (dotBit v.2 (vxor (vxor x u.1) v.1))*
  innerTerm im (ψ (a,vxor (vxor x u.1) u.1)) (ψ (a,vxor (vxor x u.1) v.1))=_
 rw[vxor_cancel,vxor_assoc]
 change _=signF (dotBit u.2 (vxor u.1 v.1))*
  innerTerm im (ψ (a,x)) (scaleC (signF (dotBit (vxor u.2 v.2) (vxor x (vxor u.1 v.1))))
  (ψ (a,vxor x (vxor u.1 v.1))))
 have h:=term_scale im (1:F) (signF (F:=F) (dotBit (vxor u.2 v.2) (vxor x (vxor u.1 v.1))))
  (ψ (a,x)) (ψ (a,vxor x (vxor u.1 v.1)))
 have hOne:scaleC (1:F) (ψ (a,x))=ψ (a,x):=by unfold scaleC;apply Prod.ext <;> grind
 rw[hOne] at h
 rw[h,sign_shift_product]
 grind
def reducedComponent {R:Type}{n:Nat}(L:List R)(im:Bool)(ψ:R×Vec n→F×F)(x y:Vec n):F:=
 sumOn L (fun a=>innerTerm im (ψ (a,y)) (ψ (a,x)))
theorem error_expectation {R:Type}{n:Nat}(L:List R)(im:Bool)(ψ:R×Vec n→F×F)(u:Label n):
 termInner L im ψ (errorVec u ψ)=traceLeft u (reducedComponent L im ψ):=by
 unfold termInner traceLeft
 rw[sum_cross,sumOn_swap]
 apply sumOn_congr
 intro x _
 unfold reducedComponent
 rw[←sumOn_mul_left]
 apply sumOn_congr
 intro a _
 unfold errorVec
 have h:=term_scale im (1:F) (signF (F:=F) (dotBit u.2 (vxor x u.1))) (ψ (a,x)) (ψ (a,vxor x u.1))
 have hOne:scaleC (1:F) (ψ (a,x))=ψ (a,x):=by unfold scaleC;apply Prod.ext <;> grind
 rw[hOne] at h
 rw[h]
 grind
theorem error_orthogonal_of_code {R:Type}{n:Nat}(L:List R)(ψ:R×Vec n→F×F)
 (G:Label n→Prop)(φ:Bool→Label n→F)
 (hDensity:∀im,reducedComponent L im ψ=densityMatrix G fullMask (φ im))
 (u v:Label n)(hNe:¬G (add u v)):
 realInner (cross L (allStates n)) (errorVec u ψ) (errorVec v ψ)=0∧
 imagInner (cross L (allStates n)) (errorVec u ψ) (errorVec v ψ)=0:=by
 constructor
 · rw[←termInner_re,term_inner_errors,error_expectation,hDensity,traceLeft_density_zero _ _ _ hNe]
   grind
 · rw[←termInner_im,term_inner_errors,error_expectation,hDensity,traceLeft_density_zero _ _ _ hNe]
   grind
theorem error_zero {R:Type}{n:Nat}(ψ:R×Vec n→F×F):errorVec zero ψ=ψ:=by
 funext ax
 unfold errorVec
 change scaleC (signF (dotBit zvec (vxor ax.2 zvec))) (ψ (ax.1,vxor ax.2 zvec))=ψ ax
 rw[vxor_zero,dotBit_zero]
 unfold signF scaleC
 cases ax
 apply Prod.ext <;> grind
theorem error_self {R:Type}{n:Nat}(L:List R)(ψ:R×Vec n→F×F)(u:Label n)
 (hNorm:realInner (cross L (allStates n)) ψ ψ=1)
 (hImag:imagInner (cross L (allStates n)) ψ ψ=0):
 realInner (cross L (allStates n)) (errorVec u ψ) (errorVec u ψ)=1∧
 imagInner (cross L (allStates n)) (errorVec u ψ) (errorVec u ψ)=0:=by
 have he:vxor u.1 u.1=zvec:=vxor_self _
 have hs:dotBit u.2 zvec=false:=by rw[dotBit_symm,dotBit_zero]
 constructor
 · rw[←termInner_re,term_inner_errors,add_self,error_zero] 
   rw[he,hs,termInner_re,hNorm]
   unfold signF
   grind
 · rw[←termInner_im,term_inner_errors,add_self,error_zero,he,hs,termInner_im,hImag]
   grind
open Classical in
theorem logical_error_vectors_orth {R:Type}{n:Nat}(L:List R)(ψ:R×Vec n→F×F)
 (G:Label n→Prop)(hG:Subspace G)(E:Mask n)(φ:Bool→Label n→F)
 (hDensity:∀im,reducedComponent L im ψ=densityMatrix G fullMask (φ im))
 (hNorm:realInner (cross L (allStates n)) ψ ψ=1)
 (hImag:imagInner (cross L (allStates n)) ψ ψ=0):
 let Ixs:=elems (Representatives (On G E) (annihilator G E))
 ComplexOrthonormal (cross L (allStates n)) Ixs (fun u=>errorVec u ψ):=by
 classical
 dsimp only
 intro u hu v hv
 have hU:Representatives (On G E) (annihilator G E) u:=(mem_elems _ _).mp hu
 have hV:Representatives (On G E) (annihilator G E) v:=(mem_elems _ _).mp hv
 by_cases h:u=v
 · subst v
   rw[if_pos rfl]
   exact error_self L ψ u hNorm hImag
 · rw[if_neg h]
   have hn:¬G (add u v):=by
     intro hmem
     have hOn:On G E (add u v):=⟨hmem,supported_add E u v hU.1.1 hV.1.1⟩
     have he:representative (On G E) u=representative (On G E) v:=
      (representative_eq_iff _ (on_subspace G E hG) _ _).mpr hOn
     rw[hU.2,hV.2] at he
     exact h he
   exact error_orthogonal_of_code L ψ G φ hDensity u v hn
#print axioms term_scale
#print axioms termInner_re
#print axioms termInner_im
#print axioms sign_square
#print axioms sign_shift_product
#print axioms term_inner_errors
#print axioms error_expectation
#print axioms error_orthogonal_of_code
#print axioms error_zero
#print axioms error_self
#print axioms logical_error_vectors_orth
end R04PauliBellOrthogonal
