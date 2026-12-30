import Std
namespace PeelingGridArithmetic
open Lean.Grind
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
theorem pos_cancel (a b c:K)(hc:0<c)(h:c*a≤c*b):a≤b:=by
 by_cases h0:a≤b
 · exact h0
 · have h1:=OrderedRing.mul_lt_mul_of_pos_left (show b<a by grind) hc
   grind
theorem chord_surplus (x d r s:K)(h:0<r+s):
    (s*(x-r*d)*(x-r*d)+r*(x+s*d)*(x+s*d))/(2*(r+s))
      =x*x/2+r*s*d*d/2:=by
  have hn:0<2*(r+s):=by grind
  have E: (s*(x-r*d)*(x-r*d)+r*(x+s*d)*(x+s*d))/(2*(r+s))*(2*(r+s))
      =s*(x-r*d)*(x-r*d)+r*(x+s*d)*(x+s*d):=by grind
  have F:(x*x/2+r*s*d*d/2)*(2*(r+s))=s*(x-r*d)*(x-r*d)+r*(x+s*d)*(x+s*d):=by grind
  let u:K:=(s*(x-r*d)*(x-r*d)+r*(x+s*d)*(x+s*d))/(2*(r+s))
  let v:K:=x*x/2+r*s*d*d/2
  have eq:(2*(r+s))*u=(2*(r+s))*v:=by
    change (2*(r+s))*u=(2*(r+s))*v
    have E1:(2*(r+s))*u=u*(2*(r+s)):=by grind
    have F1:(2*(r+s))*v=v*(2*(r+s)):=by grind
    rw[E1,F1]
    exact E.trans F.symm
  have A:=pos_cancel u v (2*(r+s)) hn (by grind)
  have B:=pos_cancel v u (2*(r+s)) hn (by grind)
  change u=v
  grind
theorem rounded_neighbor (a b A B:K)(h:-1/2≤a-b∧a-b≤1/2)
    (ha:-1/2≤A-a∧A-a≤1/2)(hb:-1/2≤B-b∧B-b≤1/2):
    -(3/2:K)≤A-B∧A-B≤3/2:=by grind
theorem round_min_center (z c rounded:K)(_hz:c≤z)(hr:c≤rounded)(hExact:z=c→rounded=c):
    0≤rounded-c∧(z=c→rounded-c=0):=by grind
theorem cap_irrelevant (A h nN L2:K)(_hA:0≤A)(hh:0<h)(hN:0<nN)
    (hScale:h*nN=L2)(hBound:A≤nN/2):
    h*A+L2/8<h*nN:=by
  have h1:=OrderedRing.mul_le_mul_of_nonneg_left hBound (show 0≤h by grind)
  have h2:=OrderedRing.mul_pos hh hN
  grind
theorem quantized_mark (Y G d lam b h:K)(hY:0≤Y)(hd:0<d)(hl:0<lam)(hh:0<h)
    (_hB:0≤b)(_hb:b≤1/16)(hScale:b=d*h)
    (hLower:b≤lam)(hUpper:lam*(1-b*b/4)≤b)
    (hnon:0≤G)(hFloor:lam*G≤d*Y∧d*Y<lam*(G+1)):
    (1-b*b/4)*Y-h≤h*G∧h*G≤Y:=by
  have left:=OrderedRing.mul_le_mul_of_nonneg_right hUpper hY
  have r1:=OrderedRing.mul_le_mul_of_nonneg_left hFloor.1 (show 0≤h by grind)
  have r2:=OrderedRing.mul_lt_mul_of_pos_left hFloor.2 hh
  have r3:=OrderedRing.mul_le_mul_of_nonneg_right hLower hnon
  have p:0<d:=hd
  have eq:b*Y=h*(d*Y):=by grind
  rw[eq] at left
  have A0:lam*(1-b*b/4)*Y≤h*(lam*(G+1)):=by grind
  have E:lam*((1-b*b/4)*Y-h)=lam*(1-b*b/4)*Y-lam*h:=by grind
  have E2:h*(lam*(G+1))=lam*(h*G)+lam*h:=by grind
  rw[E2] at A0
  have A:lam*((1-b*b/4)*Y-h)≤lam*(h*G):=by rw[E];grind
  have B:d*(h*G)≤d*Y:=by grind
  exact ⟨pos_cancel _ _ lam hl A,pos_cancel _ _ d hd B⟩
theorem floor_difference (Y Z G F d lam b h:K)
    (_hd:0<d)(hl:0<lam)(hh:0<h)(_hB:0≤b)(hScale:b=d*h)
    (hUpper:lam*(1-b*b/4)≤b)
    (h1:lam*G≤d*Y∧d*Y<lam*(G+1))
    (h2:lam*F≤d*Z∧d*Z<lam*(F+1))(hYZ:Z≤Y):
    (1-b*b/4)*(Y-Z)-h≤h*(G-F):=by
  have H:=OrderedRing.mul_le_mul_of_nonneg_right hUpper (show 0≤Y-Z by grind)
  have F1:=OrderedRing.mul_lt_mul_of_pos_left h1.2 hh
  have F2:=OrderedRing.mul_le_mul_of_nonneg_left h2.1 (show 0≤h by grind)
  apply pos_cancel _ _ lam hl
  grind
theorem step_error (prev move marks round err n h:K)
    (hMove:move≤n*h/2)(hMarks:marks≤h+(n+1)*h/2)(hRound:round≤h/2)
    (hTotal:err≤prev+move+marks+round):
    err≤prev+(n+2)*h:=by grind
end PeelingGridArithmetic
#print axioms PeelingGridArithmetic.chord_surplus
#print axioms PeelingGridArithmetic.cap_irrelevant
#print axioms PeelingGridArithmetic.quantized_mark
#print axioms PeelingGridArithmetic.floor_difference
#print axioms PeelingGridArithmetic.step_error
