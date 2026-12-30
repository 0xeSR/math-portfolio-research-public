import SmartCompactBridge
namespace SmartWedgeHessian
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_symm {n:Nat}(x y:V (K:=K) n):dot x y=dot y x:=by
 unfold dot;congr 1;funext i;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_add_right {n:Nat}(x y z:V (K:=K) n):dot x (addV y z)=dot x y+dot x z:=by
 unfold dot addV
 have he:(fun i=>x i*(y i+z i))=(fun i=>x i*y i+x i*z i):=by funext i;grind
 rw[he,sum_add]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_add_left {n:Nat}(x y z:V (K:=K) n):dot (addV x y) z=dot x z+dot y z:=by
 rw[dot_symm];rw[dot_add_right];rw[dot_symm z x,dot_symm z y]

def tangent {n:Nat}(x y e:V (K:=K) n)(a b:K):V (K:=K) n:=
 addV (addV (scale a x) (scale b y)) e
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tangent_x {n:Nat}(x y e:V (K:=K) n)(a b:K)(hx:dot e x=0):
 dot (tangent x y e a b) x=a*dot x x+b*dot y x:=by
 unfold tangent
 rw[dot_add_left,dot_add_left,dot_scale_left,dot_scale_left,hx]
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tangent_y {n:Nat}(x y e:V (K:=K) n)(a b:K)(hy:dot e y=0):
 dot (tangent x y e a b) y=a*dot x y+b*dot y y:=by
 unfold tangent
 rw[dot_add_left,dot_add_left,dot_scale_left,dot_scale_left,hy]
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tangent_dot {n:Nat}(x y e f:V (K:=K) n)(a b c d:K)
 (hex:dot e x=0)(hey:dot e y=0)(hfx:dot f x=0)(hfy:dot f y=0):
 dot (tangent x y e a b) (tangent x y f c d)=
 a*c*dot x x+(a*d+b*c)*dot x y+b*d*dot y y+dot e f:=by
 unfold tangent
 repeat rw[dot_add_left]
 repeat rw[dot_add_right]
 repeat rw[dot_scale_left]
 repeat rw[dot_scale]
 have hxy:=dot_symm y x
 have hxf:=dot_symm x f
 have hyf:=dot_symm y f
 rw[hex,hey,hxf,hyf,hfx,hfy,hxy]
 grind

-- Exact coefficients of the squared wedge norm W(t)=Gram determinant
-- of x+t ξ and y+t ζ, computed from actual coordinate inner products.
def gramW {n:Nat}(x y:V (K:=K) n):K:=dot x x*dot y y-dot x y*dot x y
def W1 {n:Nat}(x y u v:V (K:=K) n):K:=
 2*dot x u*dot y y+2*dot x x*dot y v-2*dot x y*(dot u y+dot x v)
def W2 {n:Nat}(x y u v:V (K:=K) n):K:=
 dot u u*dot y y+dot x x*dot v v+4*dot x u*dot y v-
 (dot u y+dot x v)*(dot u y+dot x v)-2*dot x y*dot u v
def W3 {n:Nat}(x y u v:V (K:=K) n):K:=
 2*dot u u*dot y v+2*dot x u*dot v v-2*(dot u y+dot x v)*dot u v
def W4 {n:Nat}(u v:V (K:=K) n):K:=dot u u*dot v v-dot u v*dot u v
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem gramW_polynomial {n:Nat}(x y u v:V (K:=K) n)(t:K):
 gramW (addV x (scale t u)) (addV y (scale t v))=
 gramW x y+t*W1 x y u v+t*t*W2 x y u v+t*t*t*W3 x y u v+t*t*t*t*W4 u v:=by
 unfold gramW W1 W2 W3 W4
 repeat rw[dot_add_left]
 repeat rw[dot_add_right]
 repeat rw[dot_scale_left]
 repeat rw[dot_scale]
 have h1:=dot_symm u x
 have h2:=dot_symm v y
 rw[h1,h2]
 grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem wedge_coefficients {n:Nat}(x y e f:V (K:=K) n)(a b c d:K)
 (hex:dot e x=0)(hey:dot e y=0)(hfx:dot f x=0)(hfy:dot f y=0):
 let u:=tangent x y e a b
 let v:=tangent x y f c d
 W1 x y u v=2*(a+d)*gramW x y ∧
 W2 x y u v=((a+d)*(a+d)+2*(a*d-b*c))*gramW x y+
    dot y y*dot e e+dot x x*dot f f-2*dot x y*dot e f:=by
 dsimp
 have h1:=tangent_x x y e a b hex
 have h2:=tangent_y x y e a b hey
 have h3:=tangent_x x y f c d hfx
 have h4:=tangent_y x y f c d hfy
 have h5:=tangent_dot x y e e a b a b hex hey hex hey
 have h6:=tangent_dot x y f f c d c d hfx hfy hfx hfy
 have h7:=tangent_dot x y e f a b c d hex hey hfx hfy
 unfold W1 W2 gramW
 rw[dot_symm x (tangent x y e a b),dot_symm y (tangent x y f c d),dot_symm x (tangent x y f c d)]
 rw[h1,h2,h3,h4,h5,h6,h7]
 rw[dot_symm y x]
 constructor <;> grind

-- Real log calculus gives (1/2 log W)'' = W2/W0 - W1²/(2 W0²).
-- With the verified polynomial coefficients this is exactly the source Hessian.
def formalLogHessian (w0 w1 w2:K):K:=w2*w0⁻¹-(2:K)⁻¹*(w1*w1)*(w0⁻¹*w0⁻¹)
theorem wedge_hessian_exact {n:Nat}(x y e f:V (K:=K) n)(a b c d:K)
 (hex:dot e x=0)(hey:dot e y=0)(hfx:dot f x=0)(hfy:dot f y=0)
 (hW:0<gramW x y):
 let u:=tangent x y e a b
 let v:=tangent x y f c d
 formalLogHessian (gramW x y) (W1 x y u v) (W2 x y u v)=
 -a*a-d*d-2*b*c+
 (dot y y*dot e e+dot x x*dot f f-2*dot x y*dot e f)*(gramW x y)⁻¹:=by
 obtain ⟨h1,h2⟩:=wedge_coefficients x y e f a b c d hex hey hfx hfy
 dsimp at h1 h2 ⊢
 unfold formalLogHessian
 rw[h1,h2]
 have hcan:gramW x y*(gramW x y)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hhalf:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 grind

-- Dual basis in the actual two-dimensional span, with exact Gram inverse.
def dualP {n:Nat}(x y:V (K:=K) n):V (K:=K) n:=
 tangent x y zeroV (dot y y*(gramW x y)⁻¹) (-(dot x y)*(gramW x y)⁻¹)
def dualQ {n:Nat}(x y:V (K:=K) n):V (K:=K) n:=
 tangent x y zeroV (-(dot x y)*(gramW x y)⁻¹) (dot x x*(gramW x y)⁻¹)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem zero_dot_left {n:Nat}(x:V (K:=K) n):dot zeroV x=0:=by rw[dot_symm,dot_zero]
theorem dual_basis_exact {n:Nat}(x y:V (K:=K) n)(hW:0<gramW x y):
 dot (dualP x y) x=1∧dot (dualP x y) y=0∧
 dot (dualQ x y) x=0∧dot (dualQ x y) y=1:=by
 have hcan:gramW x y*(gramW x y)⁻¹=1:=Field.mul_inv_cancel (by grind)
 unfold dualP dualQ
 rw[tangent_x _ _ _ _ _ (zero_dot_left x),tangent_y _ _ _ _ _ (zero_dot_left y)]
 rw[tangent_x _ _ _ _ _ (zero_dot_left x),tangent_y _ _ _ _ _ (zero_dot_left y)]
 rw[dot_symm y x]
 unfold gramW at *
 grind
theorem dual_norm_exact {n:Nat}(x y:V (K:=K) n)(hW:0<gramW x y):
 dot (dualP x y) (dualP x y)=dot y y*(gramW x y)⁻¹∧
 dot (dualQ x y) (dualQ x y)=dot x x*(gramW x y)⁻¹:=by
 have hcan:gramW x y*(gramW x y)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hP:=tangent_dot x y zeroV zeroV
   (dot y y*(gramW x y)⁻¹) (-(dot x y)*(gramW x y)⁻¹)
   (dot y y*(gramW x y)⁻¹) (-(dot x y)*(gramW x y)⁻¹)
   (zero_dot_left x) (zero_dot_left y) (zero_dot_left x) (zero_dot_left y)
 have hQ:=tangent_dot x y zeroV zeroV
   (-(dot x y)*(gramW x y)⁻¹) (dot x x*(gramW x y)⁻¹)
   (-(dot x y)*(gramW x y)⁻¹) (dot x x*(gramW x y)⁻¹)
   (zero_dot_left x) (zero_dot_left y) (zero_dot_left x) (zero_dot_left y)
 unfold dualP dualQ
 rw[hP,hQ,zero_dot_left]
 unfold gramW at *
 grind
end SmartWedgeHessian
#print axioms SmartWedgeHessian.dot_symm
#print axioms SmartWedgeHessian.dot_add_right
#print axioms SmartWedgeHessian.dot_add_left
#print axioms SmartWedgeHessian.tangent_x
#print axioms SmartWedgeHessian.tangent_y
#print axioms SmartWedgeHessian.tangent_dot
#print axioms SmartWedgeHessian.gramW_polynomial
#print axioms SmartWedgeHessian.wedge_coefficients
#print axioms SmartWedgeHessian.wedge_hessian_exact

#print axioms SmartWedgeHessian.zero_dot_left
#print axioms SmartWedgeHessian.dual_basis_exact
#print axioms SmartWedgeHessian.dual_norm_exact
