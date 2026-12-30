import WalkInverse
namespace WalkMulti
open Lean.Grind WalkAtoms WalkInverse
def fac : Nat→Nat
 | 0=>1
 | n+1=>(n+1)*fac n
theorem fac_pos (n:Nat):0<fac n:=by
 induction n with
 | zero=>decide
 | succ n ih=>exact Nat.mul_pos (by omega) ih
theorem choose_fact (n k:Nat)(hk:k≤n):
 choose n k*fac k*fac (n-k)=fac n:=by
 induction n generalizing k with
 | zero=>
   have h:k=0:=by omega
   subst k
   decide
 | succ n ih=>
   cases k with
   | zero=>simp[choose_zero,fac]
   | succ k=>
     have he:n+1-(k+1)=n-k:=by omega
     have h1:=choose_lift n k
     have h2:=ih k (by omega)
     simp only[he,fac]
     calc
       _ = ((k+1)*choose (n+1) (k+1))*fac k*fac (n-k):=by grind
       _ = ((n+1)*choose n k)*fac k*fac (n-k):=by rw[h1]
       _ = (n+1)*(choose n k*fac k*fac (n-k)):=by ac_rfl
       _ = (n+1)*fac n:=by rw[h2]
def total : List Nat→Nat
 | []=>0
 | x::l=>x+total l
def prodFac : List Nat→Nat
 | []=>1
 | x::l=>fac x*prodFac l
def prodSucc : List Nat→Nat
 | []=>1
 | x::l=>(x+1)*prodSucc l
def multinomial : List Nat→Nat
 | []=>1
 | x::l=>choose (x+total l) x*multinomial l
def inc : List Nat→List Nat
 | []=>[]
 | x::l=>(x+1)::inc l
theorem prodFac_pos (l:List Nat):0<prodFac l:=by
 induction l with
 | nil=>decide
 | cons a l ih=>exact Nat.mul_pos (fac_pos a) ih
theorem multinomial_fact (l:List Nat):multinomial l*prodFac l=fac (total l):=by
 induction l with
 | nil=>decide
 | cons x l ih=>
   have h:=choose_fact (x+total l) x (by omega)
   have he:x+total l-x=total l:=by omega
   rw[he] at h
   simp only[multinomial,prodFac,total]
   calc
     _ = (choose (x+total l) x*fac x)*(multinomial l*prodFac l):=by ac_rfl
     _ = (choose (x+total l) x*fac x)*fac (total l):=by rw[ih]
     _ = fac (x+total l):=h
theorem total_inc (l:List Nat):total (inc l)=total l+l.length:=by
 induction l with
 | nil=>rfl
 | cons x l ih=>simp only[inc,total,List.length_cons,ih];omega
theorem prod_fac_inc (l:List Nat):prodFac (inc l)=prodSucc l*prodFac l:=by
 induction l with
 | nil=>rfl
 | cons x l ih=>simp only[inc,prodFac,fac,prodSucc,ih];ac_rfl
theorem inverse_multi_term (l:List Nat):
 multinomial (inc l)*prodSucc l*fac (total l)=multinomial l*fac (total l+l.length):=by
 have h1:=multinomial_fact l
 have h2:=multinomial_fact (inc l)
 rw[prod_fac_inc,total_inc] at h2
 calc
   _ = multinomial (inc l)*prodSucc l*(multinomial l*prodFac l):=by rw[h1]
   _ = multinomial l*(multinomial (inc l)*(prodSucc l*prodFac l)):=by ac_rfl
   _ = multinomial l*fac (total l+l.length):=by rw[h2]
end WalkMulti
#print axioms WalkMulti.multinomial_fact
#print axioms WalkMulti.inverse_multi_term

