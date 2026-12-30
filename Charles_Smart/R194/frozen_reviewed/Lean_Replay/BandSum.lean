import Std
namespace BandSum
open Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def sum (f:Nat→K):Nat→K
 | 0=>0
 | n+1=>sum f n+f n
theorem sum_congr (f g:Nat→K)(n:Nat)(h:∀i,i<n→f i=g i):sum f n=sum g n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only[sum];rw[ih (by intro i hi;exact h i (by omega)),h n (by omega)]
theorem sum_add (f g:Nat→K)(n:Nat):sum (fun i=>f i+g i) n=sum f n+sum g n:=by
 induction n with
 | zero=>simp[sum];grind
 | succ n ih=>simp only[sum,ih];grind
theorem sum_neg (f:Nat→K)(n:Nat):sum (fun i=>-f i) n= -sum f n:=by
 induction n with
 | zero=>simp[sum];grind
 | succ n ih=>simp only[sum,ih];grind
theorem sum_sub (f g:Nat→K)(n:Nat):sum (fun i=>f i-g i) n=sum f n-sum g n:=by
 have he:sum (fun i=>f i-g i) n=sum (fun i=>f i+(-g i)) n:=sum_congr _ _ n (by intro i hi;grind)
 rw[he,sum_add,sum_neg];grind
theorem sum_mul_left (a:K)(f:Nat→K)(n:Nat):sum (fun i=>a*f i) n=a*sum f n:=by
 induction n with
 | zero=>simp[sum];grind
 | succ n ih=>simp only[sum,ih];grind
theorem sum_mul_right (a:K)(f:Nat→K)(n:Nat):sum (fun i=>f i*a) n=sum f n*a:=by
 induction n with
 | zero=>simp[sum];grind
 | succ n ih=>simp only[sum,ih];grind
theorem sum_nonneg (f:Nat→K)(n:Nat)(h:∀i,i<n→0≤f i):0≤sum f n:=by
 induction n with
 | zero=>simp[sum]
 | succ n ih=>
   have h1:=ih (by intro i hi;exact h i (by omega))
   have h2:=h n (by omega)
   simp only[sum];grind
theorem sum_le (f g:Nat→K)(n:Nat)(h:∀i,i<n→f i≤g i):sum f n≤sum g n:=by
 induction n with
 | zero=>simp[sum]
 | succ n ih=>
   have h1:=ih (by intro i hi;exact h i (by omega))
   have h2:=h n (by omega)
   simp only[sum];grind
theorem sum_zero (n:Nat):sum (K:=K) (fun _=>0) n=0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only[sum,ih];grind
theorem sum_swap (f:Nat→Nat→K)(n m:Nat):sum (fun i=>sum (f i) m) n=sum (fun j=>sum (fun i=>f i j) n) m:=by
 induction n with
 | zero=>simp only[sum];rw[sum_zero]
 | succ n ih=>
   rw[sum,ih]
   have he:sum (fun j=>sum (fun i=>f i j) (n+1)) m=
    sum (fun j=>sum (fun i=>f i j) n+f n j) m:=by apply sum_congr;intro j hj;rfl
   rw[he,sum_add]
def dsum (n:Nat)(f:Nat→Nat→K):K:=sum (fun i=>sum (f i) n) n
theorem dsum_congr (n:Nat)(f g:Nat→Nat→K)(h:∀i j,i<n→j<n→f i j=g i j):dsum n f=dsum n g:=by
 unfold dsum
 apply sum_congr
 intro i hi
 exact sum_congr _ _ n (fun j hj=>h i j hi hj)
theorem dsum_swap (n:Nat)(f:Nat→Nat→K):dsum n f=dsum n (fun i j=>f j i):=sum_swap f n n
theorem dsum_add (n:Nat)(f g:Nat→Nat→K):dsum n (fun i j=>f i j+g i j)=dsum n f+dsum n g:=by
 unfold dsum
 have he:sum (fun i=>sum (fun j=>f i j+g i j) n) n=
   sum (fun i=>sum (f i) n+sum (g i) n) n:=by apply sum_congr;intro i hi;exact sum_add _ _ _
 rw[he,sum_add]
theorem dsum_sub (n:Nat)(f g:Nat→Nat→K):dsum n (fun i j=>f i j-g i j)=dsum n f-dsum n g:=by
 unfold dsum
 have he:sum (fun i=>sum (fun j=>f i j-g i j) n) n=
   sum (fun i=>sum (f i) n-sum (g i) n) n:=by apply sum_congr;intro i hi;exact sum_sub _ _ _
 rw[he,sum_sub]
theorem dsum_mul (n:Nat)(a:K)(f:Nat→Nat→K):dsum n (fun i j=>a*f i j)=a*dsum n f:=by
 unfold dsum
 have he:sum (fun i=>sum (fun j=>a*f i j) n) n=
   sum (fun i=>a*sum (f i) n) n:=by apply sum_congr;intro i hi;exact sum_mul_left _ _ _
 rw[he,sum_mul_left]
theorem dsum_le (n:Nat)(f g:Nat→Nat→K)(h:∀i j,i<n→j<n→f i j≤g i j):dsum n f≤dsum n g:=by
 unfold dsum
 apply sum_le
 intro i hi
 exact sum_le _ _ n (fun j hj=>h i j hi hj)
theorem dsum_nonneg (n:Nat)(f:Nat→Nat→K)(h:∀i j,i<n→j<n→0≤f i j):0≤dsum n f:=by
 unfold dsum
 apply sum_nonneg
 intro i hi
 exact sum_nonneg _ n (fun j hj=>h i j hi hj)
theorem dsum_neg (n:Nat)(f:Nat→Nat→K):dsum n (fun i j=>-f i j)= -dsum n f:=by
 unfold dsum
 have he:sum (fun i=>sum (fun j=>-f i j) n) n=
   sum (fun i=>-sum (f i) n) n:=by apply sum_congr;intro i hi;exact sum_neg _ _
 rw[he,sum_neg]
theorem antisymmetric_zero (n:Nat)(f:Nat→Nat→K)(h:∀i j,i<n→j<n→f j i= -f i j):
 dsum n f=0:=by
 have he:=dsum_swap n f
 have h1:=dsum_congr n (fun i j=>f j i) (fun i j=>-f i j) h
 rw[h1,dsum_neg] at he
 grind
end BandSum
#print axioms BandSum.antisymmetric_zero
#print axioms BandSum.dsum_swap

