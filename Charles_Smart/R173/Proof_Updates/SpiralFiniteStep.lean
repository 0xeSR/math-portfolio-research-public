import SpiralScaling
namespace R173SpiralFiniteStep
open R173SpiralJet R173SpiralCompact R173SpiralCertificate R173SpiralIntervalIdentity R173SpiralScaling
set_option autoImplicit false
set_option maxHeartbeats 6000000

def correction (u v:Vec)(A B:Sym)(e:Rat):Rat :=
  e*(normSq u*n2 u v A B-n0 u A*normSq v)+e^2*normSq u*n3 v B

/- An exact finite nonlinear perturbation consequence, with explicit
   remainder budget. The analytic profile bounds in the paper may
   supply this budget or the equivalent uniform derivative argument. -/
theorem exact_finite_negative (u v:Vec)(A B:Sym)(e q:Rat)
    (he:0<e)(hq:0<q)(hd:0<normSq u)(hde:0<normSq (plus u v e))
    (hL:linear u v A B < -q/2)
    (hrem:correction u v A B e ≤ q*(normSq u)^2/4):
    direction (plusSym A B e) (plus u v e) < direction A u := by
  have hd2:0<(normSq u)^2:=by rw [show (normSq u)^2=normSq u*normSq u by grind];exact Rat.mul_pos hd hd
  have hN: normSq u*n1 u v A B-n0 u A*d1 u v < (-q/2)*(normSq u)^2 := by
    exact (Rat.div_lt_iff hd2).mp hL
  have hp:0<q*(normSq u)^2:=Rat.mul_pos hq hd2
  have hsum: normSq u*n1 u v A B-n0 u A*d1 u v+correction u v A B e<0:=by grind
  have hneg:e*(normSq u*n1 u v A B-n0 u A*d1 u v+correction u v A B e)<0 := (Rat.mul_neg_iff_of_pos_left he).mpr hsum
  have hden:0<normSq u*normSq (plus u v e):=Rat.mul_pos hd hde
  have hdiv:e*(normSq u*n1 u v A B-n0 u A*d1 u v+correction u v A B e)/(normSq u*normSq (plus u v e))<0:=by
    apply (Rat.div_lt_iff hden).mpr
    simpa [Rat.zero_mul] using hneg
  have hdif:=exact_difference u v A B e (Rat.ne_of_gt hd) (Rat.ne_of_gt hde)
  have hs:direction (plusSym A B e) (plus u v e)-direction A u<0:=by
    rw [hdif]
    unfold correction at hdiv
    have heq:e*(normSq u*n1 u v A B-n0 u A*d1 u v+e*(normSq u*n2 u v A B-n0 u A*normSq v)+e^2*normSq u*n3 v B)=
      e*(normSq u*n1 u v A B-n0 u A*d1 u v+(e*(normSq u*n2 u v A B-n0 u A*normSq v)+e^2*normSq u*n3 v B)):=by grind
    rw [heq]
    exact hdiv
  grind

#print axioms exact_finite_negative
end R173SpiralFiniteStep
