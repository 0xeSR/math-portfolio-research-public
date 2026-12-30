import PeelingGridArithmetic
namespace FiniteResetSpeed
open Lean.Grind PeelingGridArithmetic
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
def sum : (n:Nat)→(Fin n→K)→K
 | 0,_=>0
 | n+1,f=>f 0+sum n (fun i=>f i.succ)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_const_mul {n:Nat}(a:K)(f:Fin n→K):sum n (fun i=>a*f i)=a*sum n f:=by
 induction n with
 | zero=>simp[sum];grind
 | succ n ih=>simp only[sum];rw[ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_add {n:Nat}(f g:Fin n→K):sum n (fun i=>f i+g i)=sum n f+sum n g:=by
 induction n with
 | zero=>simp[sum];grind
 | succ n ih=>simp only[sum];rw[ih];grind
theorem sum_le {n:Nat}(f g:Fin n→K)(h:∀i,f i≤g i):sum n f≤sum n g:=by
 induction n with
 | zero=>simp[sum]
 | succ n ih=>simp only[sum];have H:=ih _ _ (fun i=>h i.succ);have H0:=h 0;grind
def dot {n:Nat}(a b:Fin n→K):K:=sum n (fun i=>a i*b i)
structure Row (K:Type)(n:Nat)[Field K][LE K] where
 w:Fin n→K
 nn:∀i,0≤w i
 one:sum n w=1
theorem row_bounds {n:Nat}(e:Row K n)(x:Fin n→K)(l u:K)(h:∀i,l≤x i∧x i≤u):
  l≤dot e.w x∧dot e.w x≤u:=by
 have lower:=sum_le (fun i=>l*e.w i) (fun i=>e.w i*x i) (by
  intro i
  have H:=OrderedRing.mul_le_mul_of_nonneg_left (h i).1 (e.nn i)
  grind)
 have upper:=sum_le (fun i=>e.w i*x i) (fun i=>u*e.w i) (by
  intro i
  have H:=OrderedRing.mul_le_mul_of_nonneg_left (h i).2 (e.nn i)
  grind)
 rw[sum_const_mul,e.one] at lower
 rw[sum_const_mul,e.one] at upper
 unfold dot
 grind
structure ResetChain (K:Type)(n:Nat)[Field K][LE K][LT K] where
 reset:Fin n
 eps:K
 pos:0<eps
 cap:eps≤1
 Q:Fin n→Row K n
def act {n:Nat}(P:ResetChain K n)(x:Fin n→K)(i:Fin n):K:=P.eps*x P.reset+(1-P.eps)*dot (P.Q i).w x
def Dact {n:Nat}(P:ResetChain K n)(e:Row K n)(x:Fin n→K)(i:Fin n):K:=x i-act P x i+dot e.w x
theorem act_bounds {n:Nat}(P:ResetChain K n)(x:Fin n→K)(l u:K)
    (h:∀i,l≤x i∧x i≤u)(i:Fin n):
    P.eps*x P.reset+(1-P.eps)*l≤act P x i∧act P x i≤P.eps*x P.reset+(1-P.eps)*u:=by
  have B:=row_bounds (P.Q i) x l u h
  have L:=OrderedRing.mul_le_mul_of_nonneg_left B.1 (show 0≤1-P.eps by have h:=P.cap;grind)
  have U:=OrderedRing.mul_le_mul_of_nonneg_left B.2 (show 0≤1-P.eps by have h:=P.cap;grind)
  unfold act
  grind
theorem fixed_constant {n:Nat}(P:ResetChain K n)(x:Fin n→K)(imin imax:Fin n)
    (ext:∀i,x imin≤x i∧x i≤x imax)(h:∀i,act P x i=x i):
    ∀i,x i=x imin:=by
  have l:=act_bounds P x (x imin) (x imax) ext imin
  have u:=act_bounds P x (x imin) (x imax) ext imax
  rw[h imin] at l;rw[h imax] at u
  have hp:=P.pos
  have eq1:P.eps*x P.reset≤P.eps*x imin:=by grind
  have eq2:P.eps*x imax≤P.eps*x P.reset:=by grind
  have a:=pos_cancel _ _ P.eps hp eq1
  have b:=pos_cancel _ _ P.eps hp eq2
  intro i
  have I:=ext i
  grind
theorem reset_matrix_kernel {n:Nat}(P:ResetChain K n)(e:Row K n)(x:Fin n→K)(imin imax:Fin n)
    (ext:∀i,x imin≤x i∧x i≤x imax)(h:∀i,Dact P e x i=0):∀i,x i=0:=by
  have L:=act_bounds P x (x imin) (x imax) ext imin
  have U:=act_bounds P x (x imin) (x imax) ext imax
  have hr:=ext P.reset
  have l0:=OrderedRing.mul_le_mul_of_nonneg_left hr.1 (show 0≤P.eps by have h:=P.pos;grind)
  have u0:=OrderedRing.mul_le_mul_of_nonneg_left hr.2 (show 0≤P.eps by have h:=P.pos;grind)
  have hmin:x imin≤act P x imin:=by grind
  have hmax:act P x imax≤x imax:=by grind
  have m:=h imin
  have M:=h imax
  unfold Dact at m M
  have ec:dot e.w x=0:=by grind
  have fixed:∀i,act P x i=x i:=by
    intro i
    have J:=h i
    unfold Dact at J
    grind
  have constant:=fixed_constant P x imin imax ext fixed
  have rb:=row_bounds e x (x imin) (x imin) (by intro i;rw[constant i];grind)
  intro i
  rw[constant i]
  grind
theorem D_rate_identity {n:Nat}(P:ResetChain K n)(e pi:Row K n)
    (R u:Fin n→K)(solve:∀i,Dact P e u i=R i)
    (station:dot pi.w (act P u)=dot pi.w u):
    dot e.w u=dot pi.w R:=by
  have H:R=(fun i=>u i+(-act P u i)+dot e.w u):=by
    funext i
    have S:=solve i
    unfold Dact at S
    grind
  unfold dot
  rw[H]
  have H2:(fun i=>pi.w i*(u i + -act P u i + dot e.w u))=
    (fun i=>pi.w i*u i+(-1)*(pi.w i*act P u i)+dot e.w u*pi.w i):=by funext i;grind
  rw[H2,sum_add,sum_add,sum_const_mul,sum_const_mul,pi.one]
  unfold dot at station ⊢
  grind
end FiniteResetSpeed
#print axioms FiniteResetSpeed.row_bounds
#print axioms FiniteResetSpeed.fixed_constant
#print axioms FiniteResetSpeed.reset_matrix_kernel
#print axioms FiniteResetSpeed.D_rate_identity
