import R04PauliOperator
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R04FiniteBessel
open Lean.Grind R04PauliOperator R04Finite
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
local instance : NatCast F := Semiring.natCast
theorem sum_nonneg {A:Type}(L:List A)(f:A→F)(h:∀a∈L,0≤f a):0≤sumOn L f:=by
 induction L with
 |nil=>change 0≤(0:F);grind
 |cons a L ih=>
   have ha:=h a (by simp)
   have hl:=ih (fun b hb=>h b (by simp[hb]))
   change 0≤f a+sumOn L f
   grind
theorem sum_sub {A:Type}(L:List A)(f g:A→F):
 sumOn L (fun a=>f a-g a)=sumOn L f-sumOn L g:=by
 have h:(fun a=>f a-g a)=(fun a=>f a+ -g a):=by funext a;grind
 rw[h,sumOn_add,sumOn_neg]
 grind
theorem sum_le {A:Type}(L:List A)(f g:A→F)(h:∀a∈L,f a≤g a):sumOn L f≤sumOn L g:=by
 have h0:=sum_nonneg L (fun a=>g a-f a) (fun a ha=>by have hh:=h a ha;grind)
 rw[sum_sub] at h0
 grind
def dot {A:Type}(L:List A)(x y:A→F):F:=sumOn L (fun a=>x a*y a)
theorem dot_symm {A:Type}(L:List A)(x y:A→F):dot L x y=dot L y x:=by
 unfold dot
 apply sumOn_congr
 intro a _
 grind
theorem dot_sub {A:Type}(L:List A)(x y z:A→F):dot L (fun a=>x a-y a) z=dot L x z-dot L y z:=by
 unfold dot
 rw[←sum_sub]
 apply sumOn_congr
 intro a _
 grind
theorem dot_sub_right {A:Type}(L:List A)(x y z:A→F):dot L x (fun a=>y a-z a)=dot L x y-dot L x z:=by
 rw[dot_symm L x,dot_sub,dot_symm L y,dot_symm L z]
theorem dot_nonneg {A:Type}(L:List A)(x:A→F):0≤dot L x x:=by
 exact sum_nonneg L _ (fun a _=>OrderedRing.mul_nonneg_iff.mpr (by grind))
theorem dot_sum {A I:Type}(L:List A)(Ixs:List I)(c:I→F)(v:I→A→F)(x:A→F):
 dot L (fun a=>sumOn Ixs (fun i=>c i*v i a)) x=
 sumOn Ixs (fun i=>c i*dot L (v i) x):=by
 unfold dot
 have he:(fun a=>sumOn Ixs (fun i=>c i*v i a)*x a)=
  (fun a=>sumOn Ixs (fun i=>c i*v i a*x a)):=by
  funext a
  rw[sumOn_mul_right]
 rw[he,sumOn_swap]
 apply sumOn_congr
 intro i _
 rw[←sumOn_mul_left]
 apply sumOn_congr
 intro a _
 grind
def Orthonormal {A I:Type}[DecidableEq I](L:List A)(Ixs:List I)(v:I→A→F):Prop:=
 ∀i∈Ixs,∀j∈Ixs,dot L (v i) (v j)=if i=j then 1 else 0
theorem projection_coeff {A I:Type}[DecidableEq I](L:List A)(Ixs:List I)(hN:Ixs.Nodup)
 (v:I→A→F)(hV:Orthonormal L Ixs v)(c:I→F)(j:I)(hj:j∈Ixs):
 dot L (fun a=>sumOn Ixs (fun i=>c i*v i a)) (v j)=c j:=by
 rw[dot_sum]
 have he:sumOn Ixs (fun i=>c i*dot L (v i) (v j))=
  sumOn Ixs (fun i=>if i=j then c i else 0):=by
   apply sumOn_congr
   intro i hi
   rw[hV i hi j hj]
   by_cases h:i=j <;> simp[h] <;> grind
 rw[he,sumOn_delta _ hN j hj c]
theorem bessel {A I:Type}[DecidableEq I](L:List A)(Ixs:List I)(hN:Ixs.Nodup)
 (v:I→A→F)(hV:Orthonormal L Ixs v)(x:A→F):
 sumOn Ixs (fun i=>dot L (v i) x*dot L (v i) x)≤dot L x x:=by
 let c:=fun i=>dot L (v i) x
 let p:=fun a=>sumOn Ixs (fun i=>c i*v i a)
 have h1:dot L p x=sumOn Ixs (fun i=>c i*c i):=dot_sum L Ixs c v x
 have h2:dot L p p=sumOn Ixs (fun i=>c i*c i):=by
   unfold p
   rw[dot_sum]
   apply sumOn_congr
   intro i hi
   rw[dot_symm L (v i)]
   rw[projection_coeff L Ixs hN v hV c i hi]
 have h3:=dot_nonneg L (fun a=>x a-p a)
 rw[dot_sub,dot_sub_right,dot_sub_right] at h3
 simp only[dot_symm L x p,h1,h2] at h3
 change sumOn Ixs (fun i=>c i*c i)≤dot L x x
 grind
#print axioms sum_nonneg
#print axioms sum_sub
#print axioms sum_le
#print axioms dot_symm
#print axioms dot_sub
#print axioms dot_sub_right
#print axioms dot_nonneg
#print axioms dot_sum
#print axioms projection_coeff
#print axioms bessel
end R04FiniteBessel
