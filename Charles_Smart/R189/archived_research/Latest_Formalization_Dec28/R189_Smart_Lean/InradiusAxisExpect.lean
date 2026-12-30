import InradiusOneAxis
import DictionaryFinite
namespace InradiusAxisExpect
open Lean.Grind SandpileGrid SandpileField SandpileWalk InradiusOneAxis InradiusBinomial DictionaryFinite
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
def walk {d:Nat}(p:Fin d→K):List (Fin d)→(K→K)→(K→K)
 |[],f=>f
 |i::is,f=>Step (p i) (walk p is f)
def countAxis {d:Nat}(i:Fin d):List (Fin d)→Nat
 |[]=>0
 |j::js=>if j=i then countAxis i js+1 else countAxis i js
def removeAxis {d:Nat}(i:Fin d):List (Fin d)→List (Fin d)
 |[]=>[]
 |j::js=>if j=i then removeAxis i js else j::removeAxis i js
theorem step_walk_comm {d:Nat}(p:Fin d→K)(a:K)(xs:List (Fin d))(f:K→K):
 Step a (walk p xs f)=walk p xs (Step a f):=by
 induction xs with
 | nil=>rfl
 | cons i is ih=>
   rw[walk,walk,step_comm,ih]
theorem walk_partition {d:Nat}(p:Fin d→K)(i:Fin d)(xs:List (Fin d)):
 walk p xs delta=walk p (removeAxis i xs) (iter (p i) (countAxis i xs)):=by
 induction xs with
 | nil=>rfl
 | cons j js ih=>
   by_cases h:j=i
   · subst j
     rw[walk,ih,step_walk_comm]
     change walk p (removeAxis i js) (Step (p i) (iter (p i) (countAxis i js)))=_
     rw[removeAxis,countAxis,if_pos rfl,if_pos rfl,iter]
   · rw[walk,ih,removeAxis,countAxis,if_neg h,if_neg h,walk]
theorem walk_bound {d:Nat}(p:Fin d→K)(xs:List (Fin d))(f:K→K)(C:K)(h:∀x,0≤f x∧f x≤C):
 ∀x,0≤walk p xs f x∧walk p xs f x≤C:=by
 induction xs with
 | nil=>exact h
 | cons i is ih=>exact step_bound _ _ _ ih
theorem projected_word_bound {d:Nat}(p:Fin d→K)(i:Fin d)(hi:p i≠0)(xs:List (Fin d))(x:K):
 0≤walk p xs delta x∧walk p xs delta x≤centralProb (countAxis i xs):=by
 rw[walk_partition p i xs]
 exact walk_bound p _ _ _ (iter_bound (p i) hi _) x
def expect (d:Nat):Nat→(List (Fin d)→K)→K
 |0,f=>f []
 |j+1,f=>(n d)⁻¹*sumF d (fun i=>expect d j (fun xs=>f (i::xs)))
theorem sumF_const {d:Nat}(a:K):sumF d (fun _=>a)=n d*a:=by
 induction d with
 | zero=>rw[sumF_zero,n_zero];grind
 | succ d ih=>rw[sumF_succ,ih,n_succ];grind
theorem expect_const (d:Nat)(hd:0<d)(j:Nat)(a:K):expect d j (fun _=>a)=a:=by
 induction j with
 | zero=>rfl
 | succ j ih=>
   rw[expect]
   have he:(fun i:Fin d=>expect d j (fun xs=>a))=fun _=>a:=funext (fun _=>ih)
   rw[he,sumF_const]
   have hN:=n_pos (K:=K) d hd
   have hc:=Field.mul_inv_cancel (show n (K:=K) d≠0 by grind)
   grind
theorem expect_congr (d j:Nat)(f g:List (Fin d)→K)(h:∀xs,f xs=g xs):
 expect d j f=expect d j g:=by rw[funext h]
theorem expect_add (d j:Nat)(f g:List (Fin d)→K):
 expect d j (fun xs=>f xs+g xs)=expect d j f+expect d j g:=by
 induction j generalizing f g with
 | zero=>rfl
 | succ j ih=>
   rw[expect,expect,expect]
   have he:(fun i:Fin d=>expect d j (fun xs=>f (i::xs)+g (i::xs)))=
     (fun i=>expect d j (fun xs=>f (i::xs))+expect d j (fun xs=>g (i::xs))):=funext (fun i=>ih _ _)
   rw[he,sumF_add]
   grind
theorem expect_sub (d j:Nat)(f g:List (Fin d)→K):
 expect d j (fun xs=>f xs-g xs)=expect d j f-expect d j g:=by
 induction j generalizing f g with
 | zero=>rfl
 | succ j ih=>
   rw[expect,expect,expect]
   have he:(fun i:Fin d=>expect d j (fun xs=>f (i::xs)-g (i::xs)))=
     (fun i=>expect d j (fun xs=>f (i::xs))-expect d j (fun xs=>g (i::xs))):=funext (fun i=>ih _ _)
   rw[he,sumF_sub]
   grind
theorem expect_scale (d j:Nat)(a:K)(f:List (Fin d)→K):expect d j (fun xs=>a*f xs)=a*expect d j f:=by
 induction j generalizing f with
 | zero=>rfl
 | succ j ih=>
   rw[expect,expect]
   have he:(fun i:Fin d=>expect d j (fun xs=>a*f (i::xs)))=(fun i=>a*expect d j (fun xs=>f (i::xs))):=funext (fun i=>ih _)
   rw[he,sumF_scale]
   grind
theorem expect_le (d:Nat)(hd:0<d)(j:Nat)(f g:List (Fin d)→K)(h:∀xs,f xs≤g xs):
 expect d j f≤expect d j g:=by
 induction j generalizing f g with
 | zero=>exact h []
 | succ j ih=>
   rw[expect,expect]
   have hI:=inv_pos _ (n_pos (K:=K) d hd)
   exact OrderedRing.mul_le_mul_of_nonneg_left (sumF_le _ _ (fun i=>ih _ _ (fun xs=>h (i::xs)))) (by grind)
theorem expect_nonneg (d:Nat)(hd:0<d)(j:Nat)(f:List (Fin d)→K)(h:∀xs,0≤f xs):0≤expect d j f:=by
 have h1:=expect_le d hd j (fun _=>0) f h
 rwa[expect_const d hd] at h1
theorem expect_pos (d:Nat)(hd:0<d)(j:Nat)(f:List (Fin d)→K)(h:∀xs,0<f xs):0<expect d j f:=by
 induction j generalizing f with
 | zero=>exact h []
 | succ j ih=>
   rw[expect]
   have hi:∀i:Fin d,0<expect d j (fun xs=>f (i::xs)):=fun i=>ih _ (fun xs=>h (i::xs))
   have hS:=sumF_single_le (fun i=>expect d j (fun xs=>f (i::xs))) (fun i=>by have h:=hi i;grind) ⟨0,hd⟩
   have hP:=hi ⟨0,hd⟩
   exact OrderedRing.mul_pos (inv_pos _ (n_pos (K:=K) d hd)) (by grind)
theorem jensen_square (d:Nat)(hd:0<d)(j:Nat)(f:List (Fin d)→K):
 expect d j f*expect d j f≤expect d j (fun xs=>f xs*f xs):=by
 let A:=expect d j f
 have h:=expect_nonneg d hd j (fun xs=>(f xs-A)*(f xs-A)) (fun xs=>sq_nonneg _)
 have he:(fun xs=>(f xs-A)*(f xs-A))=(fun xs=>f xs*f xs-(2*A)*f xs+A*A):=by funext xs;grind
 rw[he,expect_add,expect_sub,expect_scale,expect_const d hd] at h
 change A*A≤_
 change 0≤expect d j (fun xs=>f xs*f xs)-2*A*A+A*A at h
 grind
theorem sumF_one_exception {d:Nat}(i:Fin d)(A B:K):
 sumF d (fun j=>if j=i then A else B)=n d*B+(A-B):=by
 have he:(fun j:Fin d=>if j=i then A else B)=(fun j=>B+(if j=i then A-B else 0)):=by
   funext j
   by_cases h:j=i
   · rw[if_pos h,if_pos h];grind
   · rw[if_neg h,if_neg h];grind
 rw[he,sumF_add,sumF_const,sumF_single]
theorem count_expect_step (d:Nat)(hd:0<d)(j:Nat)(i:Fin d)(F:Nat→K):
 expect d (j+1) (fun xs=>F (countAxis i xs))=
 (n d)⁻¹*expect d j (fun xs=>F (countAxis i xs+1))+(1-(n d)⁻¹)*expect d j (fun xs=>F (countAxis i xs)):=by
 rw[expect]
 let A:=expect d j (fun xs=>F (countAxis i xs+1))
 let B:=expect d j (fun xs=>F (countAxis i xs))
 have he:(fun k:Fin d=>expect d j (fun xs=>F (countAxis i (k::xs))))=(fun k=>if k=i then A else B):=by
   funext k
   by_cases hk:k=i
   · rw[if_pos hk]
     congr 1
     funext xs
     rw[countAxis,if_pos hk]
   · rw[if_neg hk]
     congr 1
     funext xs
     rw[countAxis,if_neg hk]
 rw[he,sumF_one_exception]
 have h:=Field.mul_inv_cancel (show n (K:=K) d≠0 by have h:=n_pos (K:=K) d hd;grind)
 change (n (K:=K) d)⁻¹*(n d*B+(A-B))=(n d)⁻¹*A+(1-(n d)⁻¹)*B
 grind
#print axioms step_walk_comm
#print axioms walk_partition
#print axioms walk_bound
#print axioms projected_word_bound
#print axioms sumF_const
#print axioms expect_const
#print axioms expect_congr
#print axioms expect_add
#print axioms expect_sub
#print axioms expect_scale
#print axioms expect_le
#print axioms expect_nonneg
#print axioms expect_pos
#print axioms jensen_square
#print axioms sumF_one_exception
#print axioms count_expect_step
end InradiusAxisExpect

