import BandCurvature
namespace BandDyson
open Lean.Grind BandCurvature
set_option autoImplicit false
set_option linter.unusedVariables false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem signed_real_bound (a y r s e:K) (hr:0≤r)(hs:0≤s)(hy:0≤y)
 (hn:r*r=a*a+y*y) (hD:r*r+(r*s)*(r*s)≤1)
 (hpos:0<1+a*a-y*y-r*e) (hcross:1+a*a-y*y-r*e≤r*s):
 3*a*a≤y*y+2*r*e:=by
 let x:=1+a*a-y*y-r*e
 let v:=r*s
 have hx:0≤x:=by dsimp[x];grind
 have hle:x≤v:=hcross
 have hV:0≤v:=OrderedRing.mul_nonneg hr hs
 have hsq:=OrderedRing.mul_nonneg (by grind:0≤v-x) (by grind:0≤v+x)
 have h1:x*x≤v*v:=by grind
 have h2:=sq_nonneg (x-1)
 have h3:2*x-1≤x*x:=by grind
 have h4:r*r+x*x≤1:=by dsimp[v] at h1;grind
 dsimp[x] at h3 h4
 have hn2:3*(a*a)≤y*y+2*(r*e):=by grind
 grind
theorem modulus_upper (a y r e:K) (hr:0≤r)(hy:0≤y)(he:0≤e)
 (hn:r*r=a*a+y*y)(hfirst:3*a*a≤y*y+2*r*e):
 r≤e+2*y:=by
 by_cases h:r≤e+2*y
 · exact h
 · have hR:r>e+2*y:=by grind
   have h1:r>e:=by grind
   have h2:r>2*y:=by grind
   have hx:0<r:=by grind
   have h3:=OrderedRing.mul_pos hx (show 0<r-e by grind)
   have h4:=OrderedRing.mul_pos (show 0<r-2*y by grind) (show 0<r+2*y by grind)
   have h5:r*r>r*e:=by grind
   have h6:r*r>4*(y*y):=by grind
   have h7:3*(r*r)≤4*(y*y)+2*(r*e):=by grind
   grind
theorem mass_gap (r s t:K)(hr:0<r)(ht:0<t)
 (hlo:1≤2*(r*s))(hup:4*(r*s)≤1+8*(r*t⁻¹)):
 t≤8*r:=by
 have hR:1≤8*(r*t⁻¹):=by grind
 have hcan:=Field.mul_inv_cancel (show t≠0 by grind)
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hR (show 0≤t by grind)
 have he:8*(r*t⁻¹)*t=8*r*(t*t⁻¹):=by grind
 rw[he,hcan] at hmul
 grind
theorem density_from_gap (r y e t:K)(hgap:t≤8*r)(hmod:r≤e+2*y)
 (hsmall:16*e≤t):t≤32*y:=by grind
theorem dyson_stability (sigma u v y:K)(hs:0≤sigma)
 (hn:sigma*(u+v)=1)(hv:y*y≤v):
 2*sigma*y*y≤1-sigma*(u-v):=by
 have h:=OrderedRing.mul_le_mul_of_nonneg_left hv hs
 grind
#print axioms BandDyson.signed_real_bound
#print axioms BandDyson.modulus_upper
#print axioms BandDyson.mass_gap
#print axioms BandDyson.density_from_gap
#print axioms BandDyson.dyson_stability
end BandDyson
