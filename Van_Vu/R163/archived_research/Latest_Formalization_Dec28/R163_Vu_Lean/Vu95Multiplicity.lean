import Vu95CharPoly
namespace Vu95Multiplicity
open VuPolynomial Vu95CharPoly Vu95Generic Vu95Triangular Vu95CharDet Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [DecidableEq K]
def rootCount (a:K):List K→Nat
 |[]=>0
 |r::rs=>if r=a then 1+rootCount a rs else rootCount a rs
def remaining (a:K):List K→List K
 |[]=>[]
 |r::rs=>if r=a then remaining a rs else r::remaining a rs
def factorPow (a:K):Nat→List K
 |0=>[1]
 |n+1=>VuPolynomial.mul [-a,1] (factorPow a n)
theorem eval_factorPow (a x:K)(n:Nat):eval x (factorPow a n)=power (x-a) n:=by
 induction n with
 |zero=>exact eval_const x 1
 |succ n ih=>
   rw[factorPow,eval_mul,ih,eval_linear,power]
   grind
theorem power_add (x:K)(m n:Nat):power x (m+n)=power x m*power x n:=by
 induction m with
 |zero=>simp[power];grind
 |succ m ih=>
   change power x (m+1+n)=_
   have he:m+1+n=m+n+1:=by omega
   rw[he,power,ih,power]
   grind
theorem power_nonzero (x:K)(hx:x≠0)(n:Nat):power x n≠0:=by
 induction n with
 |zero=>simp[power];grind
 |succ n ih=>rw[power];grind
theorem power_zero (n:Nat)(hn:0<n):power (0:K) n=0:=by
 cases n with
 |zero=>omega
 |succ n=>rw[power];grind
theorem root_eval_split (a x:K)(rs:List K):
 eval x (rootPoly rs)=power (x-a) (rootCount a rs)*eval x (rootPoly (remaining a rs)):=by
 induction rs with
 |nil=>simp[rootPoly,polyProd,power,rootCount,remaining,eval];grind
 |cons r rs ih=>
   have h:eval x (rootPoly (r::rs))=(x-r)*eval x (rootPoly rs):=by
     unfold rootPoly
     simp only[List.map_cons,polyProd,eval_mul,eval_linear]
     grind
   rw[h,ih]
   by_cases he:r=a
   · subst r
     simp [rootCount,remaining]
     change (x-a)*(power (x-a) (rootCount a rs)*eval x (rootPoly (remaining a rs)))=power (x-a) (1+rootCount a rs)*eval x (rootPoly (remaining a rs))
     have hN:1+rootCount a rs=rootCount a rs+1:=by omega
     rw[hN,power]
     grind
   · simp only[rootCount,remaining,if_neg he]
     have h':eval x (rootPoly (r::remaining a rs))=(x-r)*eval x (rootPoly (remaining a rs)):=by
       unfold rootPoly
       simp only[List.map_cons,polyProd,eval_mul,eval_linear]
       grind
     rw[h']
     grind
theorem remaining_nonzero (a:K)(rs:List K):eval a (rootPoly (remaining a rs))≠0:=by
 induction rs with
 |nil=>simp[remaining,rootPoly,polyProd,eval];grind
 |cons r rs ih=>
   by_cases he:r=a
   · simp only[remaining,if_pos he]
     exact ih
   · rw[remaining,if_neg he]
     have h:eval a (rootPoly (r::remaining a rs))=(a-r)*eval a (rootPoly (remaining a rs)):=by
       unfold rootPoly
       simp only[List.map_cons,polyProd,eval_mul,eval_linear]
       grind
     rw[h]
     grind
def HasMultiplicity (p:List K)(a:K)(k:Nat):Prop:=
 ∃q:List K,coeffEq p (VuPolynomial.mul (factorPow a k) q)∧eval a q≠0
theorem multiplicity_of_roots (hInf:InfiniteScalars K)(p rs:List K)(hP:coeffEq p (rootPoly rs))(a:K):
 HasMultiplicity p a (rootCount a rs):=by
 refine ⟨rootPoly (remaining a rs),?_,remaining_nonzero a rs⟩
 apply evalEq_outside_coeffEq hInf _ _ []
 intro x _
 rw[coeffEq_eval _ _ hP x,eval_mul,eval_factorPow,root_eval_split]
theorem multiplicity_lt_impossible (hInf:InfiniteScalars K)(p:List K)(a:K)(k l:Nat)
 (hk:HasMultiplicity p a k)(hl:HasMultiplicity p a l)(hkl:k<l):False:=by
 obtain ⟨q,hq,hqn⟩:=hk
 obtain ⟨r,hr,hrn⟩:=hl
 let j:=l-k
 have hj:0<j:=by unfold j;omega
 have hL:l=k+j:=by unfold j;omega
 have hEq:coeffEq q (VuPolynomial.mul (factorPow a j) r):=by
   apply evalEq_outside_coeffEq hInf _ _ [a]
   intro x hx
   have hxa:x≠a:=fun he=>hx (he ▸ List.mem_cons_self)
   have hNZ:x-a≠0:=by grind
   have h1:=coeffEq_eval _ _ hq x
   have h2:=coeffEq_eval _ _ hr x
   rw[eval_mul,eval_factorPow] at h1 h2
   rw[hL,power_add] at h2
   have hn:=power_nonzero (x-a) hNZ k
   rw[eval_mul,eval_factorPow]
   grind
 have hh:=coeffEq_eval _ _ hEq a
 rw[eval_mul,eval_factorPow] at hh
 have hzero:a-a=0:=by grind
 rw[hzero,power_zero j hj] at hh
 grind
theorem multiplicity_unique (hInf:InfiniteScalars K)(p:List K)(a:K)(k l:Nat)
 (hk:HasMultiplicity p a k)(hl:HasMultiplicity p a l):k=l:=by
 by_cases h:k=l
 · exact h
 · exfalso
   by_cases ht:k<l
   · exact multiplicity_lt_impossible hInf p a k l hk hl ht
   · exact multiplicity_lt_impossible hInf p a l k hl hk (by omega)
theorem even_exact_multiplicity {m:Nat}(a b:Mask m)(hchar:(1:K)≠ -1)(hInf:InfiniteScalars K)(x:K)(k:Nat):
 HasMultiplicity (characteristic rankEven (colsEven m) (evenMat (K:=K) a b)) x k↔
 k=rootCount x (evenRoots a b):=by
 have H:=multiplicity_of_roots hInf _ _ (even_coefficient_factorization a b hchar hInf) x
 constructor
 · intro hk
   exact multiplicity_unique hInf _ x k _ hk H
 · intro hk
   rw[hk]
   exact H
theorem odd_exact_multiplicity {m:Nat}(a b:Mask m)(p q:Fin m→Bool)(z:Bool)(hchar:(1:K)≠ -1)(hInf:InfiniteScalars K)(x:K)(k:Nat):
 HasMultiplicity (characteristic rankOdd (colsOdd m) (oddMat (K:=K) a b p q z)) x k↔
 k=rootCount x (oddRoots a b z):=by
 have H:=multiplicity_of_roots hInf _ _ (odd_coefficient_factorization a b p q z hchar hInf) x
 constructor
 · intro hk
   exact multiplicity_unique hInf _ x k _ hk H
 · intro hk
   rw[hk]
   exact H
end Vu95Multiplicity
#print axioms Vu95Multiplicity.multiplicity_of_roots
#print axioms Vu95Multiplicity.multiplicity_unique
#print axioms Vu95Multiplicity.even_exact_multiplicity
#print axioms Vu95Multiplicity.odd_exact_multiplicity

