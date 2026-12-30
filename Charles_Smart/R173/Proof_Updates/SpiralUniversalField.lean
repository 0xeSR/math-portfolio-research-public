import Std
namespace R173SpiralUniversalField
open Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {F:Type} [Field F]

def P (k c p:F):F:=k-c*p
def Q (p:F):F:=p
def R (k c p r:F):F:=k*(k-1)-c*(2*k-1)*p+c*c*(p*p+r)
def M (k c p r:F):F:=(k-1)*p-c*(p*p+r)
def N (k c p r:F):F:=k-c*p+p*p+r

def D (k c p:F):F:=(P k c p)^2+p*p
def Z (k c p:F):F:=p-c*P k c p
def T (k c p m z:F):F:=m*P k c p+z*Z k c p

def vectorNumerator (k c p r m z z2:F):F :=
  let u:=P k c p; let v:=p; let a:=R k c p r;let b:=M k c p r;let e:=N k c p r
  let x:=P m c z;let y:=z;let A:=R m c z z2;let B:=M m c z z2;let C:=N m c z z2
  let d:=D k c p
  d*(A*u*u+2*B*u*v+C*v*v+2*(a*u*x+b*(u*y+v*x)+e*v*y))-
    (a*u*u+2*b*u*v+e*v*v)*2*(u*x+v*y)

/- This identity is not tied to rational scalar arithmetic. It holds
   in every field, including every real-field instance. -/
theorem universal_numerator_identity (k c p r m z z2:F):
    vectorNumerator k c p r m z z2 =
    D k c p*(Z k c p)^2*z2+2*k*Z k c p*r*(k*z-m*p)+(D k c p)^2*(c*z-m)+D k c p*(T k c p m z)^2 := by
  simp only [vectorNumerator,P,R,M,N,D,Z,T]
  grind

def S (c:F):F:=1+c*c
def X (k c p:F):F:=S c*p/k-c
def W (x:F):F:=1+x*x
def Y (c x m z:F):F:=S c*x*z+m*(1-c*x)
def den (k c p:F):F:=k*S c*(W (X k c p))^2
def cert (k c p r m z z2:F):F:=
  let s:=S c;let x:=X k c p;let w:=W x
  k*s^2*x^2*w*z2+2*s^3*x*r*(z-m*p/k)+den k c p*(c*z-m)+k*w*(Y c x m z)^2

theorem prod_ne (a b:F)(ha:a≠0)(hb:b≠0):a*b≠0 := by
  intro h
  rcases Field.of_mul_eq_zero h with h|h
  · exact ha h
  · exact hb h

theorem kX (k c p:F)(hk:k≠0): k*X k c p=Z k c p:=by
  have h:=Field.div_mul_cancel (x:=S c*p) hk
  unfold X S Z P at *
  grind

theorem DS (k c p:F)(hk:k≠0):D k c p*S c=k*k*W (X k c p):=by
  have hp:D k c p*S c=k*k+(Z k c p)^2:=by unfold D S Z P;grind
  rw [hp,←kX k c p hk]
  unfold W
  grind

theorem TY (k c p m z:F)(hk:k≠0):S c*T k c p m z=k*Y c (X k c p) m z:=by
  have hp:S c*P k c p=k-c*Z k c p:=by simp only [S,P,Z];grind
  have h:=kX k c p hk
  unfold T Y
  calc
    S c*(m*P k c p+z*Z k c p)=m*(S c*P k c p)+z*S c*Z k c p:=by grind
    _=m*(k-c*Z k c p)+z*S c*Z k c p:=by rw [hp]
    _=k*(S c*X k c p*z+m*(1-c*X k c p)):=by rw [←h];grind

/- Cleared identity after multiplying by the two actual denominators.
   It allows the real analytic proof to use exactly the same finite
   algebraic certificate, needing only nonzero denominators. -/
theorem universal_cross_identity (k c p r m z z2:F)(hk:k≠0)
    (hS:S c≠0)(_hD:D k c p≠0):
    vectorNumerator k c p r m z z2 * den k c p = cert k c p r m z z2*(D k c p)^2 := by
  let x:=X k c p
  let s:=S c
  let w:=W x
  let d:=D k c p
  let y:=Y c x m z
  let a:=z-m*p/k
  have hx:k*x=Z k c p:=kX k c p hk
  have hd:d*s=k*k*w:=DS k c p hk
  have ht:s*T k c p m z=k*y:=TY k c p m z hk
  have ha:k*a=k*z-m*p:=by
    have h:=Field.div_mul_cancel (x:=m*p) hk
    unfold a
    grind
  have hsq:d^2*s^2=k^4*w^2:=by have h:=congrArg (fun q:F=>q*q) hd;grind
  have hts:s^2*(T k c p m z)^2=k*k*y*y:=by have h:=congrArg (fun q:F=>q*q) ht;grind
  rw [universal_numerator_identity,←hx,←ha]
  change (d*(k*x)^2*z2+2*k*(k*x)*r*(k*a)+d^2*(c*z-m)+d*(T k c p m z)^2)*(k*s*w^2)=
    (k*s^2*x^2*w*z2+2*s^3*x*r*a+(k*s*w^2)*(c*z-m)+k*w*y^2)*d^2
  have h1:d*(k*x)^2*z2*(k*s*w^2)=k*s^2*x^2*w*z2*d^2:=by
    calc
      d*(k*x)^2*z2*(k*s*w^2) = k*s*x^2*w*z2*d*(k*k*w):=by grind
      _=k*s*x^2*w*z2*d*(d*s):=by rw [hd]
      _=k*s^2*x^2*w*z2*d^2:=by grind
  have h2:2*k*(k*x)*r*(k*a)*(k*s*w^2)=2*s^3*x*r*a*d^2:=by
    calc
      2*k*(k*x)*r*(k*a)*(k*s*w^2)=2*s*x*r*a*(k^4*w^2):=by grind
      _=2*s*x*r*a*(d^2*s^2):=by rw [hsq]
      _=2*s^3*x*r*a*d^2:=by grind
  have ht1:s*((T k c p m z)^2*(k*s*w^2))=s*(k*w*y^2*d):=by
    calc
      s*((T k c p m z)^2*(k*s*w^2))=k*w*w*(s^2*(T k c p m z)^2):=by grind
      _=k*w*w*(k*k*y*y):=by rw [hts]
      _=k*w*y^2*(k*k*w):=by grind
      _=k*w*y^2*(d*s):=by rw [hd]
      _=s*(k*w*y^2*d):=by grind
  have ht2:(T k c p m z)^2*(k*s*w^2)=k*w*y^2*d:=by
    have hInv:=Field.mul_inv_cancel hS
    change s*s⁻¹=1 at hInv
    grind
  have h3:d*(T k c p m z)^2*(k*s*w^2)=k*w*y^2*d^2:=by
    calc
      d*(T k c p m z)^2*(k*s*w^2)=d*((T k c p m z)^2*(k*s*w^2)):=by grind
      _=d*(k*w*y^2*d):=by rw [ht2]
      _=k*w*y^2*d^2:=by grind
  grind

theorem universal_verifier_identity (k c p r m z z2:F)(hk:k≠0)(hS:S c≠0)(hD:D k c p≠0):
    (vectorNumerator k c p r m z z2/(D k c p)^2)*den k c p=cert k c p r m z z2:=by
  have hD2:(D k c p)^2≠0:=by rw [show (D k c p)^2=D k c p*D k c p by grind];exact prod_ne _ _ hD hD
  have h:=universal_cross_identity k c p r m z z2 hk hS hD
  have hInv:=Field.mul_inv_cancel hD2
  rw [Field.div_eq_mul_inv]
  grind

#print axioms universal_numerator_identity
#print axioms universal_cross_identity
#print axioms universal_verifier_identity
end R173SpiralUniversalField
