import Std
namespace R173SpiralJet
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Vec where
  x : Rat
  y : Rat
structure Sym where
  xx : Rat
  xy : Rat
  yy : Rat

def dot (u v:Vec):Rat := u.x*v.x+u.y*v.y
def normSq (u:Vec):Rat := dot u u
def plus (u v:Vec)(e:Rat):Vec := ⟨u.x+e*v.x,u.y+e*v.y⟩
def plusSym (A B:Sym)(e:Rat):Sym := ⟨A.xx+e*B.xx,A.xy+e*B.xy,A.yy+e*B.yy⟩
def bil (A:Sym)(u v:Vec):Rat := A.xx*u.x*v.x+A.xy*(u.x*v.y+u.y*v.x)+A.yy*u.y*v.y
def quad (A:Sym)(u:Vec):Rat := bil A u u
def direction (A:Sym)(u:Vec):Rat := quad A u/normSq u

/- The normalized orthonormal polar jet. a,p,r are the actual
   angular value, first derivative and second derivative after the
   common radial scale has been removed. -/
def grad (k c a p:Rat):Vec := ⟨k*a-c*p,p⟩
def hess (k c a p r:Rat):Sym := ⟨k*(k-1)*a-c*(2*k-1)*p+c*c*r,(k-1)*p-c*r,k*a-c*p+r⟩

theorem radial_hess (k c a p r:Rat) :
    (hess k c a p r).xx=(k-1)*(k*a-c*p)-c*(k*p-c*r) := by
  simp [hess];grind

theorem mixed_hess (k c a p r:Rat) :
    (hess k c a p r).xy=(k*p-c*r)-p := by
  simp [hess];grind

theorem tangential_hess (k c a p r:Rat) :
    (hess k c a p r).yy=(grad k c a p).x+r := rfl

/- Exact expansions of the perturbed directional quadratic and
   squared norm, so the variation quotient is an algebraic identity
   and does not assume a derivative rule for a quotient. -/
def n0 (u:Vec)(A:Sym):Rat := quad A u
def n1 (u v:Vec)(A B:Sym):Rat := quad B u+2*bil A u v
def n2 (u v:Vec)(A B:Sym):Rat := quad A v+2*bil B u v
def n3 (v:Vec)(B:Sym):Rat := quad B v
def d1 (u v:Vec):Rat := 2*dot u v

theorem quad_expand (u v:Vec)(A B:Sym)(e:Rat) :
    quad (plusSym A B e) (plus u v e)=n0 u A+e*n1 u v A B+e^2*n2 u v A B+e^3*n3 v B := by
  simp [quad,bil,plusSym,plus,n0,n1,n2,n3];grind

theorem norm_expand (u v:Vec)(e:Rat) :
    normSq (plus u v e)=normSq u+e*d1 u v+e^2*normSq v := by
  simp [normSq,dot,plus,d1];grind

def linear (u v:Vec)(A B:Sym):Rat :=
  (normSq u*n1 u v A B-n0 u A*d1 u v)/(normSq u)^2

theorem product_ne_zero (a b:Rat) (ha:a≠0) (hb:b≠0) : a*b≠0 := by simp [Rat.mul_eq_zero,ha,hb]

theorem fraction_sub (a b d e:Rat) (hd:d≠0) (he:e≠0) : a/e-b/d=(a*d-b*e)/(d*e) := by
  have hde:=product_ne_zero d e hd he
  have h1:=Rat.mul_inv_cancel d hd
  have h2:=Rat.mul_inv_cancel e he
  rw [Rat.div_def,Rat.div_def,Rat.div_def,Rat.inv_mul_rev]
  grind

theorem exact_difference (u v:Vec)(A B:Sym)(e:Rat)
    (h: normSq u≠0) (he:normSq (plus u v e)≠0) :
    direction (plusSym A B e) (plus u v e)-direction A u =
      e*(normSq u*n1 u v A B-n0 u A*d1 u v +
         e*(normSq u*n2 u v A B-n0 u A*normSq v) + e^2*normSq u*n3 v B) /
        (normSq u*normSq (plus u v e)) := by
  unfold direction
  rw [quad_expand]
  have h0:n0 u A=quad A u:=rfl
  rw [←h0,fraction_sub _ _ _ _ h he]
  congr 1
  have hd:=norm_expand u v e
  grind

theorem linear_directional (u v:Vec)(A B:Sym)(h:normSq u≠0):
    linear u v A B=quad B u/normSq u+
      2*(bil A u v-dot u v*quad A u/normSq u)/normSq u := by
  unfold linear n1 n0 d1
  grind

/- Gradient never vanishes for k>0 in the positive angular ansatz. -/
theorem square_nonnegative (x:Rat) : 0≤x*x := by
  by_cases h:0≤x
  · exact Rat.mul_nonneg h h
  · have hn:0≤-x:=by grind
    have hh:=Rat.mul_nonneg hn hn
    grind

theorem square_positive (x:Rat)(h:x≠0):0<x*x := by
  have hn:=square_nonnegative x
  have hne:=product_ne_zero x x h h
  grind

theorem grad_norm_positive (k c p:Rat)(h:0<k):0<normSq (grad k c 1 p) := by
  unfold normSq dot grad
  simp
  have h1:=square_nonnegative (k-c*p)
  by_cases hp:p=0
  · have hk:k≠0:=by grind
    have hh:=square_positive k hk
    simp [hp]
    grind
  · have hh:=square_positive p hp
    grind

#print axioms radial_hess
#print axioms mixed_hess
#print axioms tangential_hess
#print axioms quad_expand
#print axioms norm_expand
#print axioms exact_difference
#print axioms linear_directional
#print axioms grad_norm_positive
end R173SpiralJet
