import KenyonEdgePhysical
namespace KenyonFreeCoordinates
open Lean.Grind R04PauliOperator R118Elimination KenyonMarginChamber KenyonEdgeCoordinates KenyonEdgePhysical
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
structure FreeMargins (m:Nat)(K:Type) where
 R:Fin (m-1)→K
 C:Fin (m-1)→K
 T:K
def freePart {m:Nat}(f:Fin (m-1)→K)(i:Nat):K:=if h:i<m-1 then f ⟨i,h⟩ else 0
def extend {m:Nat}(f:Fin (m-1)→K)(i:Nat):K:=
 if i<m-1 then freePart f i else if i=m-1 then 1-pre (freePart f) (m-1) else 0
def fromFree {m:Nat}(v:FreeMargins m K):Margins K:=⟨extend v.R,extend v.C,v.T⟩
def toFree (m:Nat)(v:Margins K):FreeMargins m K:=⟨fun i=>v.R i.val,fun i=>v.C i.val,v.T⟩
theorem extend_prefix {m:Nat}(f:Fin (m-1)→K):pre (extend f) (m-1)=pre (freePart f) (m-1):=by
 apply pre_congr_local
 intro i hi
 unfold extend
 rw[if_pos hi]
theorem extend_last {m:Nat}(f:Fin (m-1)→K):extend f (m-1)=1-pre (freePart f) (m-1):=by unfold extend;simp
theorem extend_sum {m:Nat}(hm:0<m)(f:Fin (m-1)→K):pre (extend f) m=1:=by
 have he:m-1+1=m:=by omega
 have h:=prefix_succ (extend f) (m-1)
 rw[he,extend_prefix,extend_last] at h
 grind
theorem extend_tail {m:Nat}(hm:0<m)(f:Fin (m-1)→K)(i:Nat)(hi:m≤i):extend f i=0:=by
 unfold extend
 rw[if_neg (by omega),if_neg (by omega)]
theorem fromFree_normalized {m:Nat}(hm:0<m)(v:FreeMargins m K):Normalized m (fromFree v):=
 ⟨extend_sum hm v.R,extend_sum hm v.C,fun i hi=>⟨extend_tail hm v.R i hi,extend_tail hm v.C i hi⟩⟩
theorem extend_restrict {m:Nat}(f:Fin (m-1)→K)(i:Fin (m-1)):extend f i.val=f i:=by
 unfold extend freePart
 rw[if_pos i.isLt,dif_pos i.isLt]
theorem toFree_fromFree {m:Nat}(v:FreeMargins m K):toFree m (fromFree v)=v:=by
 cases v with
 |mk R C T=>
   change FreeMargins.mk (fun i=>extend R i.val) (fun i=>extend C i.val) T=FreeMargins.mk R C T
   rw[funext (extend_restrict R),funext (extend_restrict C)]
theorem extend_original {m:Nat}(hm:0<m)(f:Nat→K)(hSum:pre f m=1)(hTail:∀i,m≤i→f i=0):
 extend (fun i:Fin (m-1)=>f i.val)=f:=by
 let g:=fun i:Fin (m-1)=>f i.val
 have hPrefix:pre (freePart g) (m-1)=pre f (m-1):=by
   apply pre_congr_local
   intro i hi
   unfold freePart g
   rw[dif_pos hi]
 funext i
 by_cases hi:i<m-1
 · change extend g i=f i
   unfold extend freePart g
   rw[if_pos hi,dif_pos hi]
 · by_cases hLast:i=m-1
   · subst i
     change extend g (m-1)=f (m-1)
     rw[extend_last,hPrefix]
     have h:=prefix_succ f (m-1)
     have he:m-1+1=m:=by omega
     rw[he,hSum] at h
     grind
   · change extend g i=f i
     rw[extend_tail hm g i (by omega),hTail i (by omega)]
theorem fromFree_toFree {m:Nat}(hm:0<m)(v:Margins K)(hn:Normalized m v):fromFree (toFree m v)=v:=by
 cases v with
 |mk R C T=>
   change Margins.mk (extend (fun i:Fin (m-1)=>R i.val)) (extend (fun i:Fin (m-1)=>C i.val)) T=Margins.mk R C T
   rw[extend_original hm R hn.1 (fun i hi=>(hn.2.2 i hi).1),
      extend_original hm C hn.2.1 (fun i hi=>(hn.2.2 i hi).2)]
def mixMargins (a:K)(u v:Margins K):Margins K:=
 ⟨fun i=>(1-a)*u.R i+a*v.R i,fun i=>(1-a)*u.C i+a*v.C i,(1-a)*u.T+a*v.T⟩
def mixEdges (a:K)(u v:EdgeData K):EdgeData K:=
 ⟨fun i=>(1-a)*u.A i+a*v.A i,fun i=>(1-a)*u.B i+a*v.B i,
  fun i=>(1-a)*u.R i+a*v.R i,fun i=>(1-a)*u.C i+a*v.C i⟩
theorem delta_mix (a:K)(u v:Margins K)(i:Nat):
 delta (mixMargins a u v).R (mixMargins a u v).C i=
 (1-a)*delta u.R u.C i+a*delta v.R v.C i:=by
 unfold delta mixMargins
 change pre (fun j=>(1-a)*u.R j+a*v.R j) i-pre (fun j=>(1-a)*u.C j+a*v.C j) i=_
 rw[prefix_linear,prefix_scale,prefix_scale,prefix_linear,prefix_scale,prefix_scale]
 grind
theorem encode_affine (m:Nat)(a:K)(u v:Margins K):
 encode m (mixMargins a u v)=mixEdges a (encode m u) (encode m v):=by
 let X:=encode m (mixMargins a u v)
 let Y:=mixEdges a (encode m u) (encode m v)
 have hA:X.A=Y.A:=by
   funext i
   change (if i<m then 1-(mixMargins a u v).R i-(mixMargins a u v).T-delta (mixMargins a u v).R (mixMargins a u v).C i else 0)=
      (1-a)*(if i<m then 1-u.R i-u.T-delta u.R u.C i else 0)+a*(if i<m then 1-v.R i-v.T-delta v.R v.C i else 0)
   by_cases hi:i<m
   · simp only[if_pos hi,delta_mix]
     change 1-((1-a)*u.R i+a*v.R i)-((1-a)*u.T+a*v.T)-((1-a)*delta u.R u.C i+a*delta v.R v.C i)=_
     grind
   · simp only[if_neg hi]
     grind
 have hB:X.B=Y.B:=by
   funext i
   change (if i<m then (mixMargins a u v).T+delta (mixMargins a u v).R (mixMargins a u v).C (i+1) else 0)=
      (1-a)*(if i<m then u.T+delta u.R u.C (i+1) else 0)+a*(if i<m then v.T+delta v.R v.C (i+1) else 0)
   by_cases hi:i<m
   · simp only[if_pos hi,delta_mix]
     change (1-a)*u.T+a*v.T+((1-a)*delta u.R u.C (i+1)+a*delta v.R v.C (i+1))=_
     grind
   · simp only[if_neg hi]
     grind
 have hR:X.R=Y.R:=rfl
 have hC:X.C=Y.C:=rfl
 have ext:∀x y:EdgeData K,x.A=y.A→x.B=y.B→x.R=y.R→x.C=y.C→x=y:=by intro x y ha hb hr hc;cases x;cases y;simp_all
 exact ext X Y hA hB hR hC
theorem free_dimension (m:Nat)(hm:0<m):(m-1)+(m-1)+1=2*m-1:=by omega
end KenyonFreeCoordinates
#print axioms KenyonFreeCoordinates.fromFree_normalized
#print axioms KenyonFreeCoordinates.fromFree_toFree
#print axioms KenyonFreeCoordinates.encode_affine

