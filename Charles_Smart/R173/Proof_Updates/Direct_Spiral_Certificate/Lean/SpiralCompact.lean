import SpiralJet
namespace R173SpiralCompact
open R173SpiralJet
set_option autoImplicit false
set_option maxHeartbeats 8000000

def U (k c p:Rat):Vec := grad k c 1 p
def A (k c p p2:Rat):Sym := hess k c 1 p (p*p+p2)
def V (m c z:Rat):Vec := grad m c 1 z
def B (m c z z2:Rat):Sym := hess m c 1 z (z*z+z2)
def d (k c p:Rat):Rat := normSq (U k c p)
def Z (k c p:Rat):Rat := p-c*(k-c*p)
def T (k c p m z:Rat):Rat := m*(k-c*p)+z*Z k c p
def N (k c p p2 m z z2:Rat):Rat :=
  d k c p*n1 (U k c p) (V m c z) (A k c p p2) (B m c z z2)-n0 (U k c p) (A k c p p2)*d1 (U k c p) (V m c z)

def rationalReduced (k c p p2 m z z2:Rat):Rat :=
  (Z k c p)^2*z2/d k c p+2*k*Z k c p*p2*(k*z-m*p)/(d k c p)^2+c*z-m+(T k c p m z)^2/d k c p

/- Polynomial identity, prior to any division. This is the exact
   simplification of the entire directional Hessian first variation. -/
theorem numerator_identity (k c p p2 m z z2:Rat) :
    N k c p p2 m z z2 =
      d k c p*(Z k c p)^2*z2+2*k*Z k c p*p2*(k*z-m*p)+
      (d k c p)^2*(c*z-m)+d k c p*(T k c p m z)^2 := by
  simp only [N,U,V,A,B,d,Z,T,n1,n0,d1,grad,hess,normSq,quad,bil,dot]
  grind

theorem reduce_fraction (D z q c t:Rat) (hD:D≠0) :
    (D*z+q+D^2*c+D*t)/D^2=z/D+q/D^2+c+t/D := by
  have hD2:D*D≠0:=product_ne_zero D D hD hD
  have hInv:=Rat.mul_inv_cancel D hD
  rw [show D^2=D*D by grind]
  rw [Rat.div_def,Rat.div_def,Rat.div_def,Rat.div_def,Rat.inv_mul_rev]
  grind

theorem linear_reduced (k c p p2 m z z2:Rat)(hk:0<k) :
    linear (U k c p) (V m c z) (A k c p p2) (B m c z z2) = rationalReduced k c p p2 m z z2 := by
  have hd:d k c p≠0:=by have hp:=grad_norm_positive k c p hk; exact Rat.ne_of_gt hp
  change N k c p p2 m z z2/(d k c p)^2=_
  rw [numerator_identity]
  have h:=reduce_fraction (d k c p) ((Z k c p)^2*z2) (2*k*Z k c p*p2*(k*z-m*p)) (c*z-m) ((T k c p m z)^2) hd
  unfold rationalReduced
  have assoc (a b c:Rat) : a+b-c=a+(b-c):=by grind
  simpa only [Rat.mul_assoc,assoc] using h

#print axioms numerator_identity
#print axioms linear_reduced
end R173SpiralCompact
