import Std
namespace WalkTail
open Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
structure Atom (K : Type) where
 w : K
 x : K
 u : K
def mass : List (Atom K)→K
 | []=>0
 | a::l=>a.w+mass l
def mean : List (Atom K)→K
 | []=>0
 | a::l=>a.w*a.x+mean l
def second : List (Atom K)→K
 | []=>0
 | a::l=>a.w*a.x*a.x+second l
def upper : List (Atom K)→K
 | []=>0
 | a::l=>a.w*a.u+upper l
def variance (c:K):List (Atom K)→K
 | []=>0
 | a::l=>a.w*(a.x-c)*(a.x-c)+variance c l
theorem variance_identity (c:K)(l:List (Atom K)):
 variance c l=second l-2*c*mean l+c*c*mass l:=by
 induction l with
 | nil=>simp[variance,second,mean,mass];grind
 | cons a l ih=>simp only[variance,second,mean,mass,ih];grind
theorem variance_nonneg (c:K)(l:List (Atom K))(h:∀ a∈l,0≤a.w):0≤variance c l:=by
 induction l with
 | nil=>simp[variance]
 | cons a l ih=>
   have ha:0≤a.w:=h a (by simp)
   have h1:0≤(a.x-c)*(a.x-c):=by
     by_cases hp:0≤a.x-c
     · exact OrderedRing.mul_nonneg hp hp
     · have hn:0≤ -(a.x-c):=by grind
       have h2:=OrderedRing.mul_nonneg hn hn
       grind
   have h2:=OrderedRing.mul_nonneg ha h1
   have h3:=ih (by intro b hb;exact h b (by simp[hb]))
   simp only[variance]
   grind
theorem jensen_normalized (l:List (Atom K))(h:∀ a∈l,0≤a.w)(hm:mass l=1):
 mean l*mean l≤second l:=by
 have h1:=variance_nonneg (mean l) l h
 rw[variance_identity,hm] at h1
 grind
theorem second_upper (l:List (Atom K))(h:∀a∈l,0≤a.w∧a.x*a.x≤a.u):second l≤upper l:=by
 induction l with
 | nil=>simp[second,upper]
 | cons a l ih=>
   have ha:=h a (by simp)
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left ha.2 ha.1
   have h2:=ih (by intro b hb;exact h b (by simp[hb]))
   simp only[second,upper]
   grind
theorem atom_average_square (l:List (Atom K))(h:∀a∈l,0≤a.w∧a.x*a.x≤a.u)(hm:mass l=1)(B:K)(hu:upper l≤B):
 mean l*mean l≤B:=by
 have h1:=jensen_normalized l (by intro a ha;exact (h a ha).1) hm
 have h2:=second_upper l h
 grind
theorem square_upper (x y:K)(hy:0≤y)(h:x*x≤y*y):x≤y:=by
 by_cases he:x≤y
 · exact he
 · have h1:0<x-y:=by grind
   have h2:0<x+y:=by grind
   have hp:=OrderedRing.mul_pos h1 h2
   grind
theorem time_term_bound (p a r s u t:K)
 (ha:0≤a)(hr:0≤r)(hs:0≤s)(hu:u=r*r)
 (hle:s≤r)(hp:p*p≤(a*s)*(a*s))(ht:t=p*u):
 t≤a*r*r*r:=by
 have h1:=square_upper p (a*s) (OrderedRing.mul_nonneg ha hs) hp
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hle ha
 have h3:p≤a*r:=by grind
 have h4:=OrderedRing.mul_le_mul_of_nonneg_right h3 (OrderedRing.mul_nonneg hr hr)
 rw[ht,hu]
 have he:a*r*(r*r)=a*r*r*r:=by grind
 rwa[he] at h4
theorem reciprocal_root_step (a b:K)(hb:0<b)(hle:b≤a)(h:a*a-b*b=a*a*b*b):
 b*b*b≤2*(a-b):=by
 have ha:0<a:=by grind
 have hc:0<a+b:=by grind
 have hb0:0≤b:=by grind
 have ha0:0≤a:=by grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hle ha0
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hle hb0
 have h3:b*(a+b)≤2*a*a:=by grind
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left h3 (OrderedRing.mul_nonneg hb0 hb0)
 have h5:(a+b)*(b*b*b)≤(a+b)*(2*(a-b)):=by grind
 by_cases he:b*b*b≤2*(a-b)
 · exact he
 · have ht:0<b*b*b-2*(a-b):=by grind
   have hp:=OrderedRing.mul_pos hc ht
   grind
def psum (term:Nat→K)(start:Nat):Nat→K
 | 0=>0
 | n+1=>psum term start n+term (start+n+1)
theorem finite_tail (r term:Nat→K)(A:K)(hA:0≤A)
 (hr:∀n:Nat,0<r (n+1)∧r (n+1)≤r n∧r n*r n-r (n+1)*r (n+1)=r n*r n*r (n+1)*r (n+1))
 (ht:∀n:Nat,term (n+1)≤A*r (n+1)*r (n+1)*r (n+1))
 (start len:Nat):psum term start len≤2*A*(r start-r (start+len)):=by
 induction len with
 | zero=>simp[psum];grind
 | succ len ih=>
   have hR:=hr (start+len)
   have h1:=reciprocal_root_step (r (start+len)) (r (start+len+1)) hR.1 hR.2.1 hR.2.2
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 hA
   have h3:=ht (start+len)
   have h4:start+(len+1)=start+len+1:=by omega
   simp only[psum]
   rw[h4]
   grind
theorem finite_radius_log_tail (r term:Nat→K)(A:K)(hA:0≤A)
 (hr:∀n:Nat,0<r (n+1)∧r (n+1)≤r n∧r n*r n-r (n+1)*r (n+1)=r n*r n*r (n+1)*r (n+1))
 (ht:∀n:Nat,term (n+1)≤A*r (n+1)*r (n+1)*r (n+1))
 (hpos:∀n,0≤r n)(start len:Nat)(E:K)(hE:2*E=psum term start len):E≤A*r start:=by
 have h:=finite_tail r term A hA hr ht start len
 have hp:=OrderedRing.mul_nonneg hA (hpos (start+len))
 grind
def coef : Nat→K
 | 0=>0
 | n+1=>coef n+1
theorem coef_nonneg (n:Nat):0≤(coef n:K):=by
 induction n with
 | zero=>simp[coef]
 | succ n ih=>simp only[coef];grind
theorem pow_nonneg (b:K)(hb:0≤b)(n:Nat):0≤b^n:=by
 induction n with
 | zero=>rw[Semiring.pow_zero];grind
 | succ n ih=>rw[Semiring.pow_succ];exact OrderedRing.mul_nonneg ih hb
theorem dimension_step (a b:K)(hb:0<b)(hle:b≤a)(h:a*a-b*b=a*a*b*b)(d:Nat):
 coef d*b^(d+2)≤2*(a^d-b^d):=by
 have hR:=reciprocal_root_step a b hb hle h
 have ha:0≤a:=by grind
 have hb0:0≤b:=by grind
 induction d with
 | zero=>simp[coef];grind
 | succ d ih=>
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right ih ha
   have hc:0≤(coef d:K)*b^(d+2):=OrderedRing.mul_nonneg (coef_nonneg d) (pow_nonneg b hb0 (d+2))
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hle hc
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left hR (pow_nonneg b hb0 d)
   have he:b^(d+1+2)=b^(d+2)*b:=by
     have hk:d+1+2=d+2+1:=by omega
     rw[hk,Semiring.pow_succ]
   have he2:b^(d+2)*b=b^d*(b*b*b):=by
     rw[Semiring.pow_succ,Semiring.pow_succ];grind
   calc
     _ = coef d*b^(d+2)*b+b^d*(b*b*b):=by
       rw[he,coef]
       have he3:(coef d+1)*(b^(d+2)*b)=coef d*b^(d+2)*b+b^(d+2)*b:=by grind
       rw[he3]
       exact congrArg (fun z:K=>coef d*b^(d+2)*b+z) he2
     _ ≤ 2*(a^d-b^d)*a+b^d*(2*(a-b)):=by grind
     _ = _ := by rw[Semiring.pow_succ a d,Semiring.pow_succ b d];grind
theorem finite_dimension_tail (r term:Nat→K)(A:K)(hA:0≤A)
 (hr:∀n:Nat,0<r (n+1)∧r (n+1)≤r n∧r n*r n-r (n+1)*r (n+1)=r n*r n*r (n+1)*r (n+1))
 (d:Nat)(ht:∀n:Nat,term (n+1)≤A*(r (n+1))^(d+2))
 (start len:Nat):coef d*psum term start len≤2*A*((r start)^d-(r (start+len))^d):=by
 induction len with
 | zero=>simp[psum];grind
 | succ len ih=>
   have hR:=hr (start+len)
   have h1:=dimension_step (r (start+len)) (r (start+len+1)) hR.1 hR.2.1 hR.2.2 d
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 hA
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left (ht (start+len)) (coef_nonneg (K:=K) d)
   have h4:start+(len+1)=start+len+1:=by omega
   simp only[psum]
   rw[h4]
   grind
theorem dimension_log_radius (r term:Nat→K)(A:K)(hA:0≤A)
 (hr:∀n:Nat,0<r (n+1)∧r (n+1)≤r n∧r n*r n-r (n+1)*r (n+1)=r n*r n*r (n+1)*r (n+1))
 (d:Nat)(ht:∀n:Nat,term (n+1)≤A*(r (n+1))^(d+2))
 (hpos:∀n,0≤r n)(start len:Nat)(E:K)(hE:2*E=psum term start len):coef d*E≤A*(r start)^d:=by
 have h:=finite_dimension_tail r term A hA hr d ht start len
 have hp:=OrderedRing.mul_nonneg hA (pow_nonneg (r (start+len)) (hpos (start+len)) d)
 rw[←hE] at h
 have he:coef d*(2*E)=2*(coef d*E):=by grind
 rw[he] at h
 have he2:2*A*((r start)^d-(r (start+len))^d)=2*(A*(r start)^d)-2*(A*(r (start+len))^d):=by grind
 rw[he2] at h
 grind
end WalkTail
#print axioms WalkTail.dimension_step
#print axioms WalkTail.finite_dimension_tail
#print axioms WalkTail.dimension_log_radius
#print axioms WalkTail.atom_average_square
#print axioms WalkTail.time_term_bound
#print axioms WalkTail.reciprocal_root_step
#print axioms WalkTail.finite_tail
#print axioms WalkTail.finite_radius_log_tail

