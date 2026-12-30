import SpiralIntervalIdentity
namespace R173SpiralScaling
open R173SpiralJet R173SpiralCompact R173SpiralCertificate R173SpiralIntervalIdentity
set_option autoImplicit false
set_option maxHeartbeats 6000000

def scaleVec (a:Rat)(u:Vec):Vec:=⟨a*u.x,a*u.y⟩
def scaleSym (a:Rat)(A:Sym):Sym:=⟨a*A.xx,a*A.xy,a*A.yy⟩

theorem scaled_norm (a:Rat)(u:Vec):normSq (scaleVec a u)=a*a*normSq u:=by simp [normSq,dot,scaleVec];grind

theorem scaled_n0 (a:Rat)(u:Vec)(A:Sym):n0 (scaleVec a u) (scaleSym a A)=a^3*n0 u A:=by
  simp [n0,quad,bil,scaleVec,scaleSym];grind

theorem scaled_n1 (a q:Rat)(u v:Vec)(A B:Sym):
    n1 (scaleVec a u) (scaleVec q v) (scaleSym a A) (scaleSym q B)=a*a*q*n1 u v A B:=by
  simp [n1,quad,bil,scaleVec,scaleSym];grind

theorem scaled_d1 (a q:Rat)(u v:Vec):d1 (scaleVec a u) (scaleVec q v)=a*q*d1 u v:=by
  simp [d1,dot,scaleVec];grind

theorem linear_scaled (a q:Rat)(u v:Vec)(A B:Sym)(ha:a≠0)(hd:normSq u≠0):
    linear (scaleVec a u) (scaleVec q v) (scaleSym a A) (scaleSym q B)=q*linear u v A B:=by
  unfold linear
  rw [scaled_norm,scaled_n1,scaled_n0,scaled_d1]
  have hA2:=product_ne_zero a a ha ha
  have hD2:=product_ne_zero (normSq u) (normSq u) hd hd
  have hScaled:=product_ne_zero _ _ hA2 hd
  have hScaled2:=product_ne_zero _ _ hScaled hScaled
  have hden:(a*a*normSq u)^2≠0:=by rw [show (a*a*normSq u)^2=(a*a*normSq u)*(a*a*normSq u) by grind];exact hScaled2
  have hden2:(normSq u)^2≠0:=by rw [show (normSq u)^2=normSq u*normSq u by grind];exact hD2
  have he:q*((normSq u*n1 u v A B-n0 u A*d1 u v)/(normSq u)^2)=
      (q*(normSq u*n1 u v A B-n0 u A*d1 u v))/(normSq u)^2:=by rw [Rat.div_def,Rat.div_def];grind
  rw [he]
  apply fraction_cross _ _ _ _ hden hden2
  grind

/-- Actual unnormalized angular jet variation inherits the negative
    margin multiplied by the positive perturbation profile q. --/
theorem scaled_verifier_margin (k c p p2 m z z2 a q:Rat)(hk:0<k)(ha:0<a)(hq:0<q)
    (h:certVal k c p p2 m z z2+certDen k c p/2<0):
    linear (scaleVec a (U k c p)) (scaleVec q (V m c z)) (scaleSym a (A k c p p2)) (scaleSym q (B m c z z2))< -q/2 :=by
  have hd:normSq (U k c p)≠0:=Rat.ne_of_gt (grad_norm_positive k c p hk)
  rw [linear_scaled a q _ _ _ _ (Rat.ne_of_gt ha) hd]
  have hm:=verifier_negative_margin k c p p2 m z z2 hk h
  have hh:linear (U k c p) (V m c z) (A k c p p2) (B m c z z2)*q< (-(1:Rat)/2)*q:=(Rat.mul_lt_mul_right hq).mpr hm
  grind

#print axioms linear_scaled
#print axioms scaled_verifier_margin
end R173SpiralScaling
