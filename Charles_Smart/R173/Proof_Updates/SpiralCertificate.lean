import SpiralCompact
namespace R173SpiralCertificate
open R173SpiralJet R173SpiralCompact
set_option autoImplicit false
set_option maxHeartbeats 6000000

def S (c:Rat):Rat := 1+c*c
def X (k c p:Rat):Rat := S c*p/k-c
def W (x:Rat):Rat := 1+x*x
def Y (c x m z:Rat):Rat := S c*x*z+m*(1-c*x)

theorem S_pos (c:Rat):0<S c := by
  unfold S
  have h:=square_nonnegative c
  grind

theorem W_pos (x:Rat):0<W x := by
  unfold W
  have h:=square_nonnegative x
  grind

theorem kX_eq_Z (k c p:Rat)(hk:k≠0):k*X k c p=Z k c p := by
  have hh:=Rat.div_mul_cancel (a:=S c*p) hk
  unfold X S Z at *
  grind

theorem dS_poly (k c p:Rat) : d k c p*S c=k*k+(Z k c p)^2 := by
  simp [d,U,normSq,dot,grad,S,Z]
  grind

theorem dS_eq (k c p:Rat)(hk:k≠0): d k c p*S c=k*k*W (X k c p) := by
  rw [dS_poly,←kX_eq_Z k c p hk]
  unfold W
  grind

theorem ST_eq (k c p m z:Rat)(hk:k≠0): S c*T k c p m z=k*Y c (X k c p) m z := by
  have hx:=kX_eq_Z k c p hk
  have hp:S c*(k-c*p)=k-c*Z k c p:=by unfold S Z;grind
  unfold T Y
  calc
    S c*(m*(k-c*p)+z*Z k c p)=m*(S c*(k-c*p))+z*S c*Z k c p := by grind
    _=m*(k-c*Z k c p)+z*S c*Z k c p := by rw [hp]
    _=k*(S c*X k c p*z+m*(1-c*X k c p)) := by rw [←hx];grind

theorem fraction_cross (a b c d:Rat)(hb:b≠0)(hd:d≠0)(h:a*d=c*b):a/b=c/d := by
  have h1:=Rat.mul_inv_cancel b hb
  have h2:=Rat.mul_inv_cancel d hd
  rw [Rat.div_def,Rat.div_def]
  grind

theorem term1_eq (D S0 k x v:Rat)(hd:D≠0)(hw:W x≠0)
    (h:D*S0=k*k*W x) : (k*x)^2*v/D=S0*x^2*v/W x := by
  apply fraction_cross _ _ _ _ hd hw
  calc
    (k*x)^2*v*W x=x^2*v*(k*k*W x) := by grind
    _=x^2*v*(D*S0) := by rw [h]
    _=S0*x^2*v*D := by grind

theorem term2_eq (D S0 k x p2 a:Rat)(hD:D≠0)(hk:k≠0)(hW:W x≠0)
    (h:D*S0=k*k*W x): 2*k*(k*x)*p2*(k*a)/D^2=2*S0^2*x*p2*a/(k*(W x)^2) := by
  have hD2:D^2≠0:=by rw [show D^2=D*D by grind];exact product_ne_zero D D hD hD
  have hW2:(W x)^2≠0:=by rw [show (W x)^2=W x*W x by grind];exact product_ne_zero _ _ hW hW
  apply fraction_cross _ _ _ _ hD2 (product_ne_zero _ _ hk hW2)
  have hsq:D^2*S0^2=k^4*(W x)^2:=by
    have h1:=congrArg (fun y:Rat=>y*y) h
    grind
  calc
    2*k*(k*x)*p2*(k*a)*(k*(W x)^2)=2*x*p2*a*(k^4*(W x)^2) := by grind
    _=2*x*p2*a*(D^2*S0^2) := by rw [hsq]
    _=2*S0^2*x*p2*a*D^2 := by grind

theorem term3_eq (D S0 k x t y:Rat)(hD:D≠0)(hS:S0≠0)(hW:W x≠0)
    (h:D*S0=k*k*W x)(ht:S0*t=k*y):t^2/D=y^2/(S0*W x) := by
  apply fraction_cross _ _ _ _ hD (product_ne_zero _ _ hS hW)
  have hsq:S0^2*t^2=k*k*y^2:=by
    have h1:=congrArg (fun q:Rat=>q*q) ht
    grind
  have he:S0*(t^2*(S0*W x))=S0*(y^2*D):=by
    calc
      S0*(t^2*(S0*W x))=(S0^2*t^2)*W x := by grind
      _=(k*k*y^2)*W x := by rw [hsq]
      _=y^2*(k*k*W x) := by grind
      _=y^2*(D*S0) := by rw [h]
      _=S0*(y^2*D) := by grind
  have hInv:=Rat.mul_inv_cancel S0 hS
  grind

def compact (k c p p2 m z z2:Rat):Rat :=
  let x:=X k c p
  S c*x^2*z2/W x+2*(S c)^2*x*p2*(z-m*p/k)/(k*(W x)^2)+c*z-m+(Y c x m z)^2/(S c*W x)

theorem compact_identity (k c p p2 m z z2:Rat)(hk:0<k):
    linear (U k c p) (V m c z) (A k c p p2) (B m c z z2)=compact k c p p2 m z z2 := by
  have hkn:k≠0:=Rat.ne_of_gt hk
  have hD:d k c p≠0:=Rat.ne_of_gt (grad_norm_positive k c p hk)
  have hS:S c≠0:=Rat.ne_of_gt (S_pos c)
  have hW:W (X k c p)≠0:=Rat.ne_of_gt (W_pos _)
  have hx:=kX_eq_Z k c p hkn
  have hd:=dS_eq k c p hkn
  have ht:=ST_eq k c p m z hkn
  have h1:=term1_eq (d k c p) (S c) k (X k c p) z2 hD hW hd
  rw [hx] at h1
  have ha:k*(z-m*p/k)=k*z-m*p:=by
    have hh:=Rat.div_mul_cancel (a:=m*p) hkn
    grind
  have h2:=term2_eq (d k c p) (S c) k (X k c p) p2 (z-m*p/k) hD hkn hW hd
  rw [hx,ha] at h2
  have h3:=term3_eq (d k c p) (S c) k (X k c p) (T k c p m z) (Y c (X k c p) m z) hD hS hW hd ht
  rw [linear_reduced k c p p2 m z z2 hk]
  unfold compact rationalReduced
  rw [h1,h2,h3]

#print axioms kX_eq_Z
#print axioms dS_eq
#print axioms ST_eq
#print axioms compact_identity
end R173SpiralCertificate
