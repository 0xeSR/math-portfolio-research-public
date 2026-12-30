import WalkInverse
namespace HomogenizationBinomial
open Lean.Grind WalkAtoms WalkInverse
theorem choose_pos (n k:Nat)(hk:k≤n):0<choose n k:=by
 induction n generalizing k with
 | zero=>have he:k=0:=by omega
         subst k
         decide
 | succ n ih=>
   cases k with
   | zero=>simp[choose]
   | succ k=>
     have h:=ih k (by omega)
     simp only[choose]
     omega
theorem weighted_peak_bound (n k:Nat):weighted n 1 k≤(k+1)*choose n (n/2):=by
 induction k with
 | zero=>simpa[weighted] using choose_peak n 0
 | succ k ih=>
   have hp:=choose_peak n (k+1)
   simp only[weighted,Nat.one_mul]
   grind
theorem central_count_bound (n:Nat):2^n≤(n+1)*choose n (n/2):=by
 have h:=weighted_peak_bound n n
 rw[binomial_sum] at h
 exact h
theorem offset_ratio (n q:Nat)(hq:q≤n):
 (n+q+1)*choose (2*n) (n+q+1)=(n-q)*choose (2*n) (n+q):=by
 have h:=choose_weight (2*n) (n+q)
 have he:(n+q)+(n-q)=2*n:=by omega
 have h' := congrArg (fun z:Nat=>z*choose (2*n) (n+q)) he
 grind
end HomogenizationBinomial
#print axioms HomogenizationBinomial.central_count_bound
#print axioms HomogenizationBinomial.offset_ratio

