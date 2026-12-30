import Std
namespace BandCurvature
open Lean.Grind
set_option autoImplicit false
set_option linter.unusedVariables false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem sq_nonneg (x:K) : 0≤x*x := by
 by_cases h:0≤x
 · exact OrderedRing.mul_nonneg h h
 · have hx:0≤-x:=by grind
   have h2:=OrderedRing.mul_nonneg hx hx
   grind
theorem first_good (a d e ap:K) (ha:1≤a) (hd:0≤d) (he:0≤e)
 (hsmall:2*(e*e)<1) (hcross:ap≤e*(a+d)):
 0<2*d*d+2*a*a-2*ap:=by
 have h1:=sq_nonneg (a-e)
 have h2:=sq_nonneg (d-e)
 have h3:=OrderedRing.mul_nonneg (by grind : 0≤a-1) (by grind : 0≤a+1)
 have h4:0≤d*d-2*d*e+e*e:=by grind
 have h5:0≤a*a-2*a*e+e*e:=by grind
 have h6:1≤a*a:=by grind
 have h7:=sq_nonneg d
 have h8:ap≤e*a+e*d:=by grind
 grind
theorem second_good (h e cross:K)(hh:0≤h)(he:0≤e)(hlarge:2*e≤h)
 (hc: -e*h≤cross) : 0≤h*h+2*cross:=by
 have h1:=OrderedRing.mul_nonneg hh (by grind:0≤h-2*e)
 grind
theorem curvature_lower (m s A B P Q target:K)
 (hm:0≤m)(hs:0<s)(hA:0≤A)(hB:0≤B)
 (hfirst:0≤2*s*A+P)(hsecond:0≤3*s⁻¹*B+2*Q)
 (ht:s⁻¹*s⁻¹*B≥target):
 m*target≤m*(4*s*s*A+2*s*P+4*s⁻¹*s⁻¹*B+2*s⁻¹*Q):=by
 have hsi:0≤s⁻¹:=by
  have hcan:=Field.mul_inv_cancel (show s≠0 by grind)
  by_cases hh:0≤s⁻¹
  · exact hh
  · have hneg:s⁻¹≤0:=by grind
    have hh:=OrderedRing.mul_nonpos_of_nonneg_of_nonpos (show 0≤s by grind) hneg
    grind
 have h1:=OrderedRing.mul_nonneg (by grind:0≤2*s) hfirst
 have h2:=OrderedRing.mul_nonneg hsi hsecond
 have h3:target≤4*s*s*A+2*s*P+4*s⁻¹*s⁻¹*B+2*s⁻¹*Q:=by grind
 exact OrderedRing.mul_le_mul_of_nonneg_left h3 hm
#print axioms BandCurvature.first_good
#print axioms BandCurvature.second_good
#print axioms BandCurvature.curvature_lower
end BandCurvature
