import SpiralCertificate
namespace R173SpiralIntervalIdentity
open R173SpiralJet R173SpiralCompact R173SpiralCertificate
set_option autoImplicit false
set_option maxHeartbeats 6000000

/- Literal algebraic expression used by the exact interval verifier
   verify_exact_simple.py. p=h', p2=h'', z=q'/q, z2=z'. -/
def certDen (k c p:Rat):Rat := k*S c*(W (X k c p))^2
def certVal (k c p p2 m z z2:Rat):Rat :=
  let s:=S c
  let x:=X k c p
  let w:=W x
  k*s^2*x^2*w*z2 + 2*s^3*x*p2*(z-m*p/k) +
    certDen k c p*(c*z-m) + k*w*(Y c x m z)^2

theorem denominator_positive (k c p:Rat)(hk:0<k):0<certDen k c p := by
  have hs:=S_pos c
  have hw:=W_pos (X k c p)
  unfold certDen
  rw [show (W (X k c p))^2=W (X k c p)*W (X k c p) by grind]
  exact Rat.mul_pos (Rat.mul_pos hk hs) (Rat.mul_pos hw hw)

theorem fraction_times (a b t:Rat)(hb:b≠0):a/b*(b*t)=a*t := by
  rw [←Rat.mul_assoc,Rat.div_mul_cancel hb]

theorem cert_multiply (k c p p2 m z z2:Rat)(hk:0<k):
    compact k c p p2 m z z2 * certDen k c p = certVal k c p p2 m z z2 := by
  let s:=S c
  let x:=X k c p
  let w:=W x
  have hs:s≠0:=Rat.ne_of_gt (S_pos c)
  have hw:w≠0:=Rat.ne_of_gt (W_pos x)
  have hk0:k≠0:=Rat.ne_of_gt hk
  have hw2:w^2≠0:=by rw [show w^2=w*w by grind];exact product_ne_zero w w hw hw
  have hkw:k*w^2≠0:=product_ne_zero _ _ hk0 hw2
  have hsw:s*w≠0:=product_ne_zero _ _ hs hw
  change (s*x^2*z2/w + 2*s^2*x*p2*(z-m*p/k)/(k*w^2)+c*z-m+(Y c x m z)^2/(s*w))*(k*s*w^2)=_
  have h1:s*x^2*z2/w*(k*s*w^2)=k*s^2*x^2*w*z2:=by
    rw [show k*s*w^2=w*(k*s*w) by grind,fraction_times _ _ _ hw]
    grind
  have h2:2*s^2*x*p2*(z-m*p/k)/(k*w^2)*(k*s*w^2)=2*s^3*x*p2*(z-m*p/k):=by
    rw [show k*s*w^2=(k*w^2)*s by grind,fraction_times _ _ _ hkw]
    grind
  have h3:(Y c x m z)^2/(s*w)*(k*s*w^2)=k*w*(Y c x m z)^2:=by
    rw [show k*s*w^2=(s*w)*(k*w) by grind,fraction_times _ _ _ hsw]
    grind
  change _=k*s^2*x^2*w*z2+2*s^3*x*p2*(z-m*p/k)+(k*s*w^2)*(c*z-m)+k*w*(Y c x m z)^2
  grind

theorem verifier_identity (k c p p2 m z z2:Rat)(hk:0<k):
    linear (U k c p) (V m c z) (A k c p p2) (B m c z z2) * certDen k c p = certVal k c p p2 m z z2 := by
  rw [compact_identity k c p p2 m z z2 hk]
  exact cert_multiply k c p p2 m z z2 hk

theorem verifier_negative_margin (k c p p2 m z z2:Rat)(hk:0<k)
    (h:certVal k c p p2 m z z2+certDen k c p/2<0):
    linear (U k c p) (V m c z) (A k c p p2) (B m c z z2)< -(1:Rat)/2 := by
  have hd:=denominator_positive k c p hk
  have hval:=verifier_identity k c p p2 m z z2 hk
  apply (Rat.mul_lt_mul_right hd).mp
  have hhalf: -(1:Rat)/2*certDen k c p=-(certDen k c p/2):=by grind
  rw [hval,hhalf]
  grind

#print axioms denominator_positive
#print axioms verifier_identity
#print axioms verifier_negative_margin
end R173SpiralIntervalIdentity
