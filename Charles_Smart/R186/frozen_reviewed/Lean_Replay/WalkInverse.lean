import WalkAtoms
namespace WalkInverse
open Lean.Grind WalkAtoms
theorem choose_over (n k:Nat)(hk:n<k):choose n k=0:=by
 induction n generalizing k with
 | zero=>cases k with
   | zero=>omega
   | succ k=>rfl
 | succ n ih=>
   cases k with
   | zero=>omega
   | succ k=>simp only[choose,ih k (by omega),ih (k+1) (by omega),Nat.zero_add]
def weighted (n:Nat)(a:Nat):Nat→Nat
 | 0=>choose n 0
 | k+1=>a*weighted n a k+choose n (k+1)
theorem weighted_zero (n a:Nat):weighted n a 0=1:=choose_zero n
theorem weighted_pascal (n a k:Nat):weighted (n+1) a (k+1)=weighted n a (k+1)+weighted n a k:=by
 induction k with
 | zero=>
   simp only[weighted,choose_zero,choose]
   grind
 | succ k ih=>
   simp only[weighted,choose] at *
   grind
theorem binomial_sum (n a:Nat):weighted n a n=(a+1)^n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   rw[weighted_pascal,show weighted n a (n+1)=a*weighted n a n by simp[weighted,choose_over n (n+1) (by omega)]]
   rw[ih,Nat.pow_succ]
   grind
def inverseNumerator (n a:Nat):Nat→Nat
 | 0=>choose (n+1) 1
 | k+1=>a*inverseNumerator n a k+choose (n+1) (k+2)
theorem inverse_split (n a k:Nat):weighted (n+1) a (k+1)=a^(k+1)+inverseNumerator n a k:=by
 induction k with
 | zero=>simp[weighted,choose_zero,inverseNumerator]
 | succ k ih=>
   simp only[weighted,inverseNumerator] at *
   rw[Nat.pow_succ]
   grind
theorem inverse_exact (n a:Nat):a^(n+1)+inverseNumerator n a n=(a+1)^(n+1):=by
 rw[←inverse_split,binomial_sum]
theorem weighted_count_term (n k:Nat):(k+1)*choose (n+1) (k+1)=(n+1)*choose n k:=choose_lift n k
theorem inverse_upper (n a:Nat):inverseNumerator n a n≤(a+1)^(n+1):=by
 have h:=inverse_exact n a
 omega
end WalkInverse
#print axioms WalkInverse.inverse_exact
#print axioms WalkInverse.weighted_count_term
#print axioms WalkInverse.inverse_upper

