import R04CodeRange_v2
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R04ProjectorSpan
open Lean.Grind SyncPauli R04CSS R04Finite R04PauliOperator R04FiniteBessel R04ComplexBessel R04IsometricRecovery R04CodeRange R04PauliBellTrace R04SupportRank
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
local instance : NatCast F := Semiring.natCast
theorem term_zero_of_sum_zero {A:Type}(L:List A)(f:A→F)(hn:∀a∈L,0≤f a)(hz:sumOn L f=0):
 ∀a∈L,f a=0:=by
 induction L with
 | nil=>simp
 | cons x L ih=>
   have hx:=hn x (by simp)
   have hL:∀a∈L,0≤f a:=fun a ha=>hn a (by simp[ha])
   have hs:=sum_nonneg L f hL
   change f x+sumOn L f=0 at hz
   have hx0:f x=0:=by grind
   have hs0:sumOn L f=0:=by grind
   intro a ha
   rcases List.mem_cons.mp ha with h|h
   · subst a;exact hx0
   · exact ih hL hs0 a h
theorem sum_const_one {A:Type}(L:List A):sumOn L (fun _=>(1:F))=(L.length:F):=by
 induction L with
 | nil => simp only[sumOn,List.length_nil,Semiring.natCast_zero]
 | cons a L ih =>
   simp only[sumOn,List.length_cons,Semiring.natCast_add,Semiring.natCast_one,ih]
   grind
theorem projector_spans {A I:Type}[DecidableEq I](L:List A)(Is:List I)(hN:Is.Nodup)
 (v:I→A→F)(hV:Orthonormal L Is v)(P:A→A→F)
 (hrow:∀a∈L,dot L (P a) (P a)=P a a)
 (hFix:∀a∈L,∀i∈Is,dot L (v i) (P a)=v i a)
 (hTrace:sumOn L (fun a=>P a a)=(Is.length:F))
 (x:A→F)(hx:∀a∈L,dot L (P a) x=x a):
 ∀a∈L,sumOn Is (fun i=>dot L (v i) x*v i a)=x a:=by
 let D:=fun a=>P a a-sumOn Is (fun i=>v i a*v i a)
 have hD:∀a∈L,0≤D a:=by
   intro a ha
   have hh:=bessel L Is hN v hV (P a)
   have he:sumOn Is (fun i=>dot L (v i) (P a)*dot L (v i) (P a))=
       sumOn Is (fun i=>v i a*v i a):=by
     apply sumOn_congr
     intro i hi
     rw[hFix a ha i hi]
   rw[he,hrow a ha] at hh
   unfold D
   grind
 have hSum:sumOn L D=0:=by
   unfold D
   rw[sum_sub,hTrace,sumOn_swap]
   have he:sumOn Is (fun i=>sumOn L (fun a=>v i a*v i a))=sumOn Is (fun _=>1):=by
     apply sumOn_congr
     intro i hi
     change dot L (v i) (v i)=1
     rw[hV i hi i hi,if_pos rfl]
   rw[he,sum_const_one]
   grind
 have hD0:=term_zero_of_sum_zero L D hD hSum
 intro a ha
 let c:=fun i=>v i a
 let p:=fun z=>sumOn Is (fun i=>c i*v i z)
 have hp1:dot L p (P a)=sumOn Is (fun i=>c i*c i):=by
   unfold p
   rw[dot_sum]
   apply sumOn_congr
   intro i hi
   rw[hFix a ha i hi]
 have hp2:dot L p p=sumOn Is (fun i=>c i*c i):=by
   unfold p
   rw[dot_sum]
   apply sumOn_congr
   intro i hi
   rw[dot_symm L (v i)]
   rw[projection_coeff L Is hN v hV c i hi]
 have hEq:dot L (fun z=>P a z-p z) (fun z=>P a z-p z)=0:=by
   rw[dot_sub,dot_sub_right,dot_sub_right]
   rw[dot_symm L (P a) p,hp1,hp2,hrow a ha]
   have hh:=hD0 a ha
   change P a a-sumOn Is (fun i=>c i*c i)=0 at hh
   grind
 have hPoint:∀z∈L,P a z=p z:=by
   intro z hz
   have h0:=term_zero_of_sum_zero L (fun z=>(P a z-p z)*(P a z-p z))
     (fun y _=>OrderedRing.mul_nonneg_iff.mpr (by grind)) hEq z hz
   grind
 have hpx:dot L p x=dot L (P a) x:=by
   unfold dot
   apply sumOn_congr
   intro z hz
   rw[hPoint z hz]
 rw[hx a ha] at hpx
 unfold p at hpx
 rw[dot_sum] at hpx
 rw[←hpx]
 apply sumOn_congr
 intro i _
 unfold c
 grind
#print axioms term_zero_of_sum_zero
#print axioms sum_const_one
#print axioms projector_spans
theorem complex_code_span_from_projector {B:Type}[DecidableEq B]{n:Nat}
 (M:List B)(hM:M.Nodup)(U:B→Vec n→F×F)(hU:ComplexOrthonormal (allStates n) M U)
 (G:Label n→Prop)(c:Label n→F×F)
 (P:(Vec n×Bool)→(Vec n×Bool)→F)
 (hrow:∀a∈complexCoordinates (allStates n),dot (complexCoordinates (allStates n)) (P a) (P a)=P a a)
 (hFix:∀a∈complexCoordinates (allStates n),∀i∈complexCoordinates M,
  dot (complexCoordinates (allStates n)) (realBasis U i) (P a)=realBasis U i a)
 (hTrace:sumOn (complexCoordinates (allStates n)) (fun a=>P a a)=((complexCoordinates M).length:F))
 (hCode:∀s,code G c s→∀a∈complexCoordinates (allStates n),dot (complexCoordinates (allStates n)) (P a) (realLift s)=realLift s a):
 ∀s,code G c s→∃z:B→F×F,applyU M U z=s:=by
 intro s hs
 let coeff:=fun i=>dot (complexCoordinates (allStates n)) (realBasis U i) (realLift s)
 let z:=fun b=>(coeff (b,false),coeff (b,true))
 have hP:=projector_spans (complexCoordinates (allStates n)) (complexCoordinates M)
  (cross_nodup _ _ hM (by decide)) (realBasis U) (double_orthonormal (allStates n) M U hU)
  P hrow hFix hTrace (realLift s) (hCode s hs)
 have hz:realLift z=coeff:=by
   funext bc
   rcases bc with ⟨b,k⟩
   cases k <;> rfl
 have hEq:∀a:Vec n×Bool,realLift (applyU M U z) a=realLift s a:=by
   intro a
   rw[realLift_applyU,hz]
   apply hP a
   unfold complexCoordinates
   apply (cross_mem _ _ a).2
   constructor
   · exact (listSupportedVec_mem _ _).mpr (allStates_support a.1)
   · cases a.2 <;> simp
 refine ⟨z,?_⟩
 funext a
 apply Prod.ext
 · exact hEq (a,false)
 · exact hEq (a,true)
#print axioms complex_code_span_from_projector
end R04ProjectorSpan
