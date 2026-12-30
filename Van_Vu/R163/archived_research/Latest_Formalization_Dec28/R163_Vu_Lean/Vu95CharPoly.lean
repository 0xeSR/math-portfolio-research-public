import VuPolynomial
import Vu95CharDet
namespace Vu95CharPoly
open VuPolynomial Vu95Generic Vu95Triangular Vu95CharDet VuDetWords VuDetRows VuDetMultiply VuDetSimilarity VuDetRank Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
def polySum : List (List K)→List K
 |[]=>[]
 |p::ps=>VuPolynomial.add p (polySum ps)
def polyProd : List (List K)→List K
 |[]=>[1]
 |p::ps=>VuPolynomial.mul p (polyProd ps)
theorem eval_polySum (x:K)(ps:List (List K)):eval x (polySum ps)=(ps.map (eval x)).sum:=by
 induction ps with
 |nil=>rfl
 |cons p ps ih=>simp only[polySum,eval_add,List.map_cons,List.sum_cons,ih]
theorem eval_polyProd (x:K)(ps:List (List K)):eval x (polyProd ps)=(ps.map (eval x)).prod:=by
 induction ps with
 |nil=>exact eval_const x 1
 |cons p ps ih=>simp only[polyProd,eval_mul,List.map_cons,List.prod_cons,ih]
def edgePoly {X:Type}[DecidableEq X](M:X→X→K)(i j:X):List K:=[-M i j,identity i j]
theorem edge_eval {X:Type}[DecidableEq X](M:X→X→K)(i j:X)(x:K):
 eval x (edgePoly M i j)=shift M x i j:=by
 unfold edgePoly shift
 rw[eval_linear]
 grind
def rowPoly {X:Type}[DecidableEq X](M:X→X→K):List X→List X→List K
 |[],[]=>[1]
 |i::is,j::js=>VuPolynomial.mul (edgePoly M i j) (rowPoly M is js)
 |_,_=>[]
theorem rowPoly_eval {X:Type}[DecidableEq X](M:X→X→K)(xs w:List X)(x:K):
 eval x (rowPoly M xs w)=rowProd (xs.map (shift M x)) w:=by
 induction xs generalizing w with
 |nil=>cases w with |nil=>exact eval_const x 1 |cons j w=>rfl
 |cons i xs ih=>
   cases w with
   |nil=>rfl
   |cons j w=>simp only[rowPoly,eval_mul,edge_eval,ih,List.map_cons,rowProd]
def characteristic {X:Type}[DecidableEq X](rank:X→Nat)(cols:List X)(M:X→X→K):List K:=
 polySum ((words cols cols.length).map (fun w=>VuPolynomial.scale (orient rank w) (rowPoly M cols w)))
theorem characteristic_eval {X:Type}[DecidableEq X](rank:X→Nat)(cols:List X)(M:X→X→K)(x:K):
 eval x (characteristic rank cols M)=det rank cols (shift M x):=by
 unfold characteristic det detRows
 rw[eval_polySum,List.map_map,List.length_map]
 apply congrArg List.sum
 apply List.map_congr_left
 intro w _
 simp only[Function.comp_apply,eval_scale,rowPoly_eval]
def rootPoly (roots:List K):List K:=polyProd (roots.map (fun r=>[-r,1]))
theorem rootPoly_eval (roots:List K)(x:K):eval x (rootPoly roots)=(roots.map (fun r=>x-r)).prod:=by
 unfold rootPoly
 rw[eval_polyProd,List.map_map]
 apply congrArg List.prod
 apply List.map_congr_left
 intro r _
 change eval x [-r,1]=x-r
 rw[eval_linear]
 grind
def evenRoots {m:Nat}(a b:Mask m):List K:=
 (List.finRange m).map (fun i=>sign (a i i)+sign (b i i))++List.replicate m 0
def oddRoots {m:Nat}(a b:Mask m)(z:Bool):List K:=evenRoots a b++[sign z]
theorem prod_const_replicate (m:Nat)(x:K):(List.replicate m x).prod=power x m:=by
 induction m with
 |zero=>rfl
 |succ m ih=>simp only[List.replicate_succ,List.prod_cons,power,ih]
theorem rootProd_zero_replicate (m:Nat)(x:K):
 ((List.replicate m (0:K)).map (fun r=>x-r)).prod=power x m:=by
 induction m with
 |zero=>rfl
 |succ m ih=>
   simp only[List.replicate_succ,List.map_cons,List.prod_cons,power,ih]
   grind
theorem evenRoot_eval {m:Nat}(a b:Mask m)(x:K):
 eval x (rootPoly (evenRoots a b))=prodFin (fun i=>x-sign (K:=K) (a i i)-sign (b i i))*power x m:=by
 rw[rootPoly_eval]
 unfold evenRoots
 rw[prod_append,List.map_map,rootProd_zero_replicate]
 have he:(List.finRange m).map (fun i=>x-(sign (K:=K) (a i i)+sign (b i i)))=
    (List.finRange m).map (fun i=>x-sign (K:=K) (a i i)-sign (b i i)):=by
   apply List.map_congr_left
   intro i _
   grind
 change ((List.finRange m).map (fun i=>x-(sign (K:=K) (a i i)+sign (b i i)))).prod*power x m=_
 rw[he]
 rfl
theorem oddRoot_eval {m:Nat}(a b:Mask m)(z:Bool)(x:K):
 eval x (rootPoly (oddRoots a b z))=prodFin (fun i=>x-sign (K:=K) (a i i)-sign (b i i))*power x m*(x-sign z):=by
 rw[rootPoly_eval]
 unfold oddRoots
 rw[prod_append,←rootPoly_eval,evenRoot_eval]
 simp
 grind
theorem even_coefficient_factorization {m:Nat}(a b:Mask m)(hchar:(1:K)≠ -1)(hInf:InfiniteScalars K):
 coeffEq (characteristic rankEven (colsEven m) (evenMat (K:=K) a b)) (rootPoly (evenRoots (K:=K) a b)):=by
 apply evalEq_outside_coeffEq hInf _ _ []
 intro x _
 rw[characteristic_eval,even_characteristic a b hchar,evenRoot_eval]
theorem odd_coefficient_factorization {m:Nat}(a b:Mask m)(p q:Fin m→Bool)(z:Bool)(hchar:(1:K)≠ -1)(hInf:InfiniteScalars K):
 coeffEq (characteristic rankOdd (colsOdd m) (oddMat (K:=K) a b p q z)) (rootPoly (oddRoots (K:=K) a b z)):=by
 apply evalEq_outside_coeffEq hInf _ _ []
 intro x _
 rw[characteristic_eval,odd_characteristic a b p q z hchar,oddRoot_eval]
end Vu95CharPoly
#print axioms Vu95CharPoly.characteristic_eval
#print axioms Vu95CharPoly.even_coefficient_factorization
#print axioms Vu95CharPoly.odd_coefficient_factorization

