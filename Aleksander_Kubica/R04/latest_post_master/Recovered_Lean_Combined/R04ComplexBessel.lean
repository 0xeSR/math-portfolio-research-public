import R04FiniteBessel
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R04ComplexBessel
open Lean.Grind R04PauliOperator R04Finite R04FiniteBessel
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
local instance : NatCast F := Semiring.natCast
theorem sum_cross {A B:Type}(L:List A)(M:List B)(f:A×B→F):
 sumOn (cross L M) f=sumOn L (fun a=>sumOn M (fun b=>f (a,b))):=by
 induction L with
 |nil=>rfl
 |cons a L ih=>
   have happ:∀l m:List (A×B),sumOn (l++m) f=sumOn l f+sumOn m f:=by
     intro l m
     induction l with
     |nil=>simp only[List.nil_append,sumOn];grind
     |cons x l ih=>simp only[List.cons_append,sumOn,ih];grind
   simp only[cross,List.flatMap_cons]
   rw[happ,sumOn_map]
   change sumOn M (f ∘ fun b=>(a,b))+sumOn (cross L M) f=_
   rw[ih]
   rfl
def realLift {A:Type}(x:A→F×F)(a:A×Bool):F:=if a.2 then (x a.1).2 else (x a.1).1
def rotate {A:Type}(x:A→F×F)(a:A):F×F:=(-(x a).2,(x a).1)
def complexCoordinates {A:Type}(L:List A):List (A×Bool):=cross L [false,true]
def realInner {A:Type}(L:List A)(x y:A→F×F):F:=
 sumOn L (fun a=>(x a).1*(y a).1+(x a).2*(y a).2)
def imagInner {A:Type}(L:List A)(x y:A→F×F):F:=
 sumOn L (fun a=> -(x a).2*(y a).1+(x a).1*(y a).2)
theorem lift_dot {A:Type}(L:List A)(x y:A→F×F):
 dot (complexCoordinates L) (realLift x) (realLift y)=realInner L x y:=by
 unfold dot complexCoordinates realInner
 rw[sum_cross]
 apply sumOn_congr
 intro a _
 simp only[sumOn,realLift,Bool.false_eq_true,if_false,if_true]
 grind
theorem rotate_real {A:Type}(L:List A)(x y:A→F×F):
 realInner L (rotate x) y=imagInner L x y:=rfl
theorem rotate_both {A:Type}(L:List A)(x y:A→F×F):
 realInner L (rotate x) (rotate y)=realInner L x y:=by
 unfold realInner
 apply sumOn_congr
 intro a _
 unfold rotate
 grind
theorem rotate_right {A:Type}(L:List A)(x y:A→F×F):
 realInner L x (rotate y)= -imagInner L x y:=by
 unfold realInner imagInner
 rw[←sumOn_neg]
 apply sumOn_congr
 intro a _
 unfold rotate
 grind
def ComplexOrthonormal {A I:Type}[DecidableEq I](L:List A)(Ixs:List I)(v:I→A→F×F):Prop:=
 ∀i∈Ixs,∀j∈Ixs,realInner L (v i) (v j)=(if i=j then 1 else 0)∧imagInner L (v i) (v j)=0
def realBasis {A I:Type}(v:I→A→F×F)(i:I×Bool):A×Bool→F:=
 realLift (if i.2 then rotate (v i.1) else v i.1)
theorem double_orthonormal {A I:Type}[DecidableEq I](L:List A)(Ixs:List I)(v:I→A→F×F)
 (hV:ComplexOrthonormal L Ixs v):
 Orthonormal (complexCoordinates L) (complexCoordinates Ixs) (realBasis v):=by
 rintro ⟨i,b⟩ hi ⟨j,c⟩ hj
 have hi':i∈Ixs:=((cross_mem Ixs [false,true] (i,b)).mp hi).1
 have hj':j∈Ixs:=((cross_mem Ixs [false,true] (j,c)).mp hj).1
 have h:=hV i hi' j hj'
 cases b <;> cases c <;> simp only[realBasis,if_true,if_false,Bool.false_eq_true,lift_dot]
 · simpa using h.1
 · rw[rotate_right,h.2]
   simp
   grind
 · rw[rotate_real,h.2]
   simp
 · rw[rotate_both]
   simpa using h.1
theorem complex_bessel {A I:Type}[DecidableEq I](L:List A)(Ixs:List I)(hN:Ixs.Nodup)
 (v:I→A→F×F)(hV:ComplexOrthonormal L Ixs v)(x:A→F×F):
 sumOn Ixs (fun i=>realInner L (v i) x*realInner L (v i) x+
   imagInner L (v i) x*imagInner L (v i) x)≤realInner L x x:=by
 have h:=bessel (complexCoordinates L) (complexCoordinates Ixs) (cross_nodup _ _ hN (by decide))
  (realBasis v) (double_orthonormal L Ixs v hV) (realLift x)
 unfold complexCoordinates at h
 rw[sum_cross] at h
 have he:sumOn Ixs (fun a=>sumOn [false,true]
    (fun b=>dot (cross L [false,true]) (realBasis v (a,b)) (realLift x)*
      dot (cross L [false,true]) (realBasis v (a,b)) (realLift x)))=
    sumOn Ixs (fun i=>realInner L (v i) x*realInner L (v i) x+
      imagInner L (v i) x*imagInner L (v i) x):=by
   apply sumOn_congr
   intro i _
   change sumOn [false,true] (fun b=>dot (complexCoordinates L) (realBasis v (i,b)) (realLift x)*
      dot (complexCoordinates L) (realBasis v (i,b)) (realLift x))=_
   simp only[sumOn,realBasis,Bool.false_eq_true,if_false,if_true,lift_dot,rotate_real]
   grind
 rw[he] at h
 change _≤dot (complexCoordinates L) (realLift x) (realLift x) at h
 rwa[lift_dot] at h
#print axioms sum_cross
#print axioms lift_dot
#print axioms rotate_real
#print axioms rotate_both
#print axioms rotate_right
#print axioms double_orthonormal
#print axioms complex_bessel
end R04ComplexBessel
