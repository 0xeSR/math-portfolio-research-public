import Std
namespace VuPolynomial
open Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
def eval (x:K):List K→K
 |[]=>0
 |a::p=>a+x*eval x p
def add : List K→List K→List K
 |[],q=>q
 |p,[]=>p
 |a::p,b::q=>(a+b)::add p q
def scale (a:K)(p:List K):List K:=p.map (fun x=>a*x)
def mul : List K→List K→List K
 |[],_=>[]
 |a::p,q=>add (scale a q) (0::mul p q)
theorem eval_add (x:K)(p q:List K):eval x (add p q)=eval x p+eval x q:=by
 induction p generalizing q with
 |nil=>simp[add,eval];grind
 |cons a p ih=>
   cases q with
   |nil=>simp[add,eval];grind
   |cons b q=>simp only[add,eval,ih];grind
theorem eval_scale (x a:K)(p:List K):eval x (scale a p)=a*eval x p:=by
 induction p with
 |nil=>simp[scale,eval];grind
 |cons b p ih=>
   change a*b+x*eval x (scale a p)=a*(b+x*eval x p)
   rw[ih];grind
theorem eval_mul (x:K)(p q:List K):eval x (mul p q)=eval x p*eval x q:=by
 induction p with
 |nil=>simp[mul,eval];grind
 |cons a p ih=>rw[mul,eval_add,eval_scale];simp only[eval,ih];grind
theorem eval_zero_cons (x:K)(p:List K):eval x (0::p)=x*eval x p:=by simp only[eval];grind
theorem eval_const (x a:K):eval x [a]=a:=by simp[eval];grind
theorem eval_linear (x a b:K):eval x [a,b]=a+x*b:=by simp[eval];grind
def coeff : List K→Nat→K
 |[],_=>0
 |a::_,0=>a
 |_::p,k+1=>coeff p k
def coeffEq (p q:List K):Prop:=∀k,coeff p k=coeff q k
def allZero (p:List K):Prop:=∀k,coeff p k=0
theorem coeff_add (p q:List K)(k:Nat):coeff (add p q) k=coeff p k+coeff q k:=by
 induction p generalizing q k with
 |nil=>simp[add,coeff];grind
 |cons a p ih=>
   cases q with
   |nil=>simp[add,coeff];grind
   |cons b q=>cases k <;> simp[add,coeff,ih]
theorem coeff_scale (a:K)(p:List K)(k:Nat):coeff (scale a p) k=a*coeff p k:=by
 induction p generalizing k with
 |nil=>simp[scale,coeff];grind
 |cons b p ih=>
   cases k with
   |zero=>rfl
   |succ k=>exact ih k
theorem allZero_eval (p:List K)(h:allZero p)(x:K):eval x p=0:=by
 induction p with
 |nil=>rfl
 |cons a p ih=>
   have ha:a=0:=h 0
   have hp:allZero p:=fun k=>h (k+1)
   rw[eval,ha,ih hp]
   grind
theorem coeffEq_eval (p q:List K)(h:coeffEq p q)(x:K):eval x p=eval x q:=by
 have hz:allZero (add p (scale (-1) q)):=by
   intro k
   rw[coeff_add,coeff_scale,h k]
   grind
 have H:=allZero_eval _ hz x
 rw[eval_add,eval_scale] at H
 grind
def quotient (a:K):List K→List K
 |[]=>[]
 |[_]=>[]
 |_::b::p=>eval a (b::p)::quotient a (b::p)
theorem quotient_length (a:K)(p:List K):(quotient a p).length=p.length-1:=by
 induction p with
 |nil=>rfl
 |cons b p ih=>
   cases p with
   |nil=>rfl
   |cons c p=>
     simp only[quotient,List.length_cons] at *
     omega
theorem eval_divdiff (a x:K)(p:List K):
 eval x p-eval a p=(x-a)*eval x (quotient a p):=by
 induction p with
 |nil=>simp[eval,quotient];grind
 |cons b p ih=>
   cases p with
   |nil=>simp[eval,quotient];grind
   |cons c p=>
     change b+x*eval x (c::p)-(b+a*eval a (c::p))=(x-a)*(eval a (c::p)+x*eval x (quotient a (c::p)))
     grind
theorem quotient_zero (a:K)(p:List K)(h:allZero (quotient a p))(ha:eval a p=0):allZero p:=by
 induction p with
 |nil=>intro k;rfl
 |cons b p ih=>
   cases p with
   |nil=>
     have hb:b=0:=by rw[eval_const] at ha;exact ha
     intro k
     cases k <;> simp[coeff,hb]
   |cons c p=>
     have h1:eval a (c::p)=0:=h 0
     have h2:allZero (quotient a (c::p)):=fun k=>h (k+1)
     have hp:=ih h2 h1
     rw[eval,h1] at ha
     have hb:b=0:=by grind
     intro k
     cases k with
     |zero=>exact hb
     |succ k=>exact hp k
def InfiniteScalars (K:Type):Prop:=∀xs:List K,∃x:K,x∉xs
theorem eval_zero_outside (hInf:InfiniteScalars K)(p:List K)(exceptions:List K)
 (h:∀x,x∉exceptions→eval x p=0):allZero p:=by
 let P:=fun n:Nat=>∀p:List K,p.length=n→∀exceptions:List K,
   (∀x,x∉exceptions→eval x p=0)→allZero p
 have H:∀n,P n:=by
   intro n
   induction n using Nat.strongRecOn with
   |ind n ih=>
     intro p hp exceptions h
     cases p with
     |nil=>intro k;rfl
     |cons b p=>
       obtain ⟨a,ha⟩:=hInf exceptions
       have hroot:=h a ha
       have hLen:(quotient a (b::p)).length<n:=by
         rw[quotient_length]
         simp only[List.length_cons] at hp ⊢
         omega
       have hq:∀x,x∉a::exceptions→eval x (quotient a (b::p))=0:=by
         intro x hx
         have hne:x≠a:=fun he=>hx (he ▸ List.mem_cons_self)
         have hnx:x∉exceptions:=fun hm=>hx (List.mem_cons_of_mem _ hm)
         have hh:=eval_divdiff a x (b::p)
         rw[h x hnx,hroot] at hh
         grind
       have hz:=ih _ hLen (quotient a (b::p)) rfl (a::exceptions) hq
       exact quotient_zero a (b::p) hz hroot
 exact H p.length p rfl exceptions h
theorem evalEq_outside_coeffEq (hInf:InfiniteScalars K)(p q:List K)(exceptions:List K)
 (h:∀x,x∉exceptions→eval x p=eval x q):coeffEq p q:=by
 have hZ:allZero (add p (scale (-1) q)):=by
   apply eval_zero_outside hInf _ exceptions
   intro x hx
   rw[eval_add,eval_scale,h x hx]
   grind
 intro k
 have hh:=hZ k
 rw[coeff_add,coeff_scale] at hh
 grind
end VuPolynomial
#print axioms VuPolynomial.eval_mul
#print axioms VuPolynomial.evalEq_outside_coeffEq

