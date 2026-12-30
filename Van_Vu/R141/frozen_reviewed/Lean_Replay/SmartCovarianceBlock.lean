import SmartWedgeHessian
namespace SmartCovarianceBlock
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
abbrev Matrix (n:Nat):=Fin n→Fin n→K
def mv {n:Nat}(A:Matrix (K:=K) n)(x:V (K:=K) n):V (K:=K) n:=fun i=>dot (A i) x
def bilin {n:Nat}(A:Matrix (K:=K) n)(x y:V (K:=K) n):K:=dot x (mv A y)
def Symmetric {n:Nat}(A:Matrix (K:=K) n):Prop:=∀i j,A i j=A j i
def PSD {n:Nat}(A:Matrix (K:=K) n):Prop:=Symmetric A∧∀v,0≤bilin A v v
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_comm {n m:Nat}(f:Fin n→Fin m→K):sumV (fun i=>sumV (f i))=sumV (fun j=>sumV (fun i=>f i j)):=by
 induction n with
 |zero=>simp only[sumV];rw[sum_zero]
 |succ n ih=>simp only[sumV];rw[ih,←sum_add]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mv_add {n:Nat}(A:Matrix (K:=K) n)(x y:V (K:=K) n):mv A (addV x y)=addV (mv A x) (mv A y):=by
 funext i;unfold mv addV;exact dot_add_right (A i) x y
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mv_scale {n:Nat}(A:Matrix (K:=K) n)(x:V (K:=K) n)(a:K):mv A (scale a x)=scale a (mv A x):=by
 funext i;unfold mv scale;exact dot_scale (A i) x a
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilin_add_left {n:Nat}(A:Matrix (K:=K) n)(x y z:V (K:=K) n):
 bilin A (addV x y) z=bilin A x z+bilin A y z:=by unfold bilin;rw[dot_add_left]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilin_add_right {n:Nat}(A:Matrix (K:=K) n)(x y z:V (K:=K) n):
 bilin A x (addV y z)=bilin A x y+bilin A x z:=by unfold bilin;rw[mv_add,dot_add_right]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilin_scale_left {n:Nat}(A:Matrix (K:=K) n)(x y:V (K:=K) n)(a:K):
 bilin A (scale a x) y=a*bilin A x y:=by unfold bilin;rw[dot_scale_left]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilin_scale_right {n:Nat}(A:Matrix (K:=K) n)(x y:V (K:=K) n)(a:K):
 bilin A x (scale a y)=a*bilin A x y:=by unfold bilin;rw[mv_scale,dot_scale]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilin_expansion {n:Nat}(A:Matrix (K:=K) n)(x y:V (K:=K) n):
 bilin A x y=sumV (fun i=>sumV (fun j=>x i*A i j*y j)):=by
 unfold bilin dot mv
 congr 1;funext i
 have he:(fun j=>x i*A i j*y j)=(fun j=>x i*(A i j*y j)):=by funext j;grind
 rw[he,sum_scale]
 rfl
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilin_symm {n:Nat}(A:Matrix (K:=K) n)(h:Symmetric A)(x y:V (K:=K) n):
 bilin A x y=bilin A y x:=by
 rw[bilin_expansion,bilin_expansion,sum_comm]
 -- Match the transposed double sum entrywise.
 congr 1;funext i;congr 1;funext j
 rw[h j i];grind
theorem psd_projection_bound {n:Nat}(A:Matrix (K:=K) n)(hA:PSD A)(u z:V (K:=K) n)
 (hz:0<bilin A z z):
 (bilin A u z)*(bilin A u z)*(bilin A z z)⁻¹≤bilin A u u:=by
 let s:= -(bilin A u z)*(bilin A z z)⁻¹
 have h:=hA.2 (addV u (scale s z))
 rw[bilin_add_left,bilin_add_right,bilin_add_right,bilin_scale_right,bilin_scale_left,bilin_scale_left,bilin_scale_right] at h
 rw[bilin_symm A hA.1 z u] at h
 have hc:bilin A z z*(bilin A z z)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have he:bilin A u u+s*bilin A u z+(s*bilin A u z+s*(s*bilin A z z))=
     bilin A u u-bilin A u z*bilin A u z*(bilin A z z)⁻¹:=by
   unfold s
   grind
 rw[he] at h
 grind
-- Source cross-covariance Z=-t(aq)(ap)^T/(sqrt(A1)*sqrt(A2)).
def crossMatrix {n:Nat}(A:Matrix (K:=K) n)(p q:V (K:=K) n)(t r s:K):Matrix (K:=K) n:=
 fun i j=>-t*(r*s)⁻¹*(mv A q i*mv A p j)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cross_form {n:Nat}(A:Matrix (K:=K) n)(p q u v:V (K:=K) n)(t r s:K):
 bilin (crossMatrix A p q t r s) u v= -t*(r*s)⁻¹*(bilin A u q*bilin A v p):=by
 unfold bilin
 unfold dot mv crossMatrix
 change sumV (fun i:Fin n=>u i*sumV (fun j:Fin n=>-t*(r*s)⁻¹*((sumV fun k=>A i k*q k)*(sumV fun k=>A j k*p k))*v j))=
   -t*(r*s)⁻¹*((sumV fun i=>u i*(sumV fun k=>A i k*q k))*(sumV fun j=>v j*(sumV fun k=>A j k*p k)))
 have he:(fun i:Fin n=>u i*sumV (fun j:Fin n=>-t*(r*s)⁻¹*
    ((sumV fun k=>A i k*q k)*(sumV fun k=>A j k*p k))*v j))=
   (fun i=>-t*(r*s)⁻¹*((u i*(sumV fun k=>A i k*q k))*(sumV fun j=>v j*(sumV fun k=>A j k*p k)))):=by
   funext i
   have h:(fun j:Fin n=>-t*(r*s)⁻¹*((sumV fun k=>A i k*q k)*(sumV fun k=>A j k*p k))*v j)=
       (fun j=> (-t*(r*s)⁻¹*(sumV fun k=>A i k*q k))*(v j*(sumV fun k=>A j k*p k))):=by funext j;grind
   rw[h,sum_scale]
   grind
 rw[he]
 have he2:(fun i:Fin n=>-t*(r*s)⁻¹*(u i*(sumV fun k=>A i k*q k)*(sumV fun j=>v j*(sumV fun k=>A j k*p k))))=
   (fun i=> (-t*(r*s)⁻¹*(sumV fun j=>v j*(sumV fun k=>A j k*p k)))*(u i*(sumV fun k=>A i k*q k))):=by funext i;grind
 rw[he2,sum_scale];grind

-- Actual block quadratic positivity, no matrix square root or spectral
-- factorization assumed; exact completion of two projected squares.
theorem rank_one_covariance_block_psd {n:Nat}(A:Matrix (K:=K) n)(hA:PSD A)
 (p q u v:V (K:=K) n)(t r s:K)(hr:0<r)(hs:0<s)
 (hR:r*r=bilin A p p)(hS:s*s=bilin A q q):
 0≤bilin A u u+2*bilin (crossMatrix A p q t r s) u v+t*t*bilin A v v:=by
 have hq:0<bilin A q q:=by have h:=OrderedRing.mul_pos hs hs;grind
 have hp:0<bilin A p p:=by have h:=OrderedRing.mul_pos hr hr;grind
 have hU:=psd_projection_bound A hA u q hq
 have hV:=psd_projection_bound A hA v p hp
 rw[←hR] at hV
 rw[←hS] at hU
 let a:=bilin A u q
 let b:=bilin A v p
 have hrInv:r*r⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hsInv:s*s⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hrr:r*r*(r*r)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hss:s*s*(s*s)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hrs:r*s*(r*s)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have he1:a*a*(s*s)⁻¹=(a*s⁻¹)*(a*s⁻¹):=by grind
 have he2:b*b*(r*r)⁻¹=(b*r⁻¹)*(b*r⁻¹):=by grind
 change a*a*(s*s)⁻¹≤bilin A u u at hU
 change b*b*(r*r)⁻¹≤bilin A v v at hV
 rw[he1] at hU
 rw[he2] at hV
 have hV2:=OrderedRing.mul_le_mul_of_nonneg_left hV (square_nonnegative t)
 have hSq:=square_nonnegative (a*s⁻¹-t*b*r⁻¹)
 have hInv:(r*s)⁻¹=r⁻¹*s⁻¹:=by grind
 have hSqEq:(a*s⁻¹-t*b*r⁻¹)*(a*s⁻¹-t*b*r⁻¹)=
    (a*s⁻¹)*(a*s⁻¹)+2*(-t*(r*s)⁻¹*(a*b))+t*t*((b*r⁻¹)*(b*r⁻¹)):=by rw[hInv];grind
 rw[hSqEq] at hSq
 rw[cross_form]
 change 0≤bilin A u u+2*(-t*(r*s)⁻¹*(a*b))+t*t*bilin A v v
 grind
end SmartCovarianceBlock
#print axioms SmartCovarianceBlock.sum_comm
#print axioms SmartCovarianceBlock.mv_add
#print axioms SmartCovarianceBlock.mv_scale
#print axioms SmartCovarianceBlock.bilin_add_left
#print axioms SmartCovarianceBlock.bilin_add_right
#print axioms SmartCovarianceBlock.bilin_scale_left
#print axioms SmartCovarianceBlock.bilin_scale_right
#print axioms SmartCovarianceBlock.bilin_expansion
#print axioms SmartCovarianceBlock.bilin_symm
#print axioms SmartCovarianceBlock.psd_projection_bound
#print axioms SmartCovarianceBlock.cross_form
#print axioms SmartCovarianceBlock.rank_one_covariance_block_psd
