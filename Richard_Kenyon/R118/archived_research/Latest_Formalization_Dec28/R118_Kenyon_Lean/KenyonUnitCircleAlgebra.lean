import KenyonPhysicalChamber
namespace KenyonUnitCircleAlgebra
open Lean.Grind SmartRealCompactness R04PauliOperator R118Elimination R118Degree R118RimGraph R118Symmetric R118SymmetricInverse R118RootCount KenyonComplexCompact KenyonComplexEmbedding KenyonFTADirection KenyonFTASplit KenyonEdgePhysical
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
theorem re_sub (c:Coords K F)(x y:F):c.re (x-y)=c.re x-c.re y:=by
 have he:x-y=x+(-y):=by grind
 rw[he,c.add_re,re_neg]
 grind
theorem im_sub (c:Coords K F)(x y:F):c.im (x-y)=c.im x-c.im y:=by
 have he:x-y=x+(-y):=by grind
 rw[he,c.add_im,im_neg]
 grind
theorem inverse_parts (c:Coords K F)(u:F)(hu:u≠0):
 c.re u⁻¹*normSq c u=c.re u∧c.im u⁻¹*normSq c u= -c.im u:=by
 have he:u*u⁻¹=1:=Field.mul_inv_cancel hu
 have hr:=congrArg c.re he
 have hi:=congrArg c.im he
 rw[c.mul_re,c.one_re] at hr
 rw[c.mul_im,c.one_im] at hi
 unfold normSq
 constructor <;> grind
theorem real_ratio_identity (c:Coords K F)(z w:F)(h:z≠w):
 (2*c.re (z/(z-w))-1)*normSq c (z-w)=normSq c z-normSq c w:=by
 let u:=z-w
 have hu:u≠0:=by unfold u;grind
 have hI:=inverse_parts c u hu
 have he:z/(z-w)=z*u⁻¹:=by unfold u;grind
 rw[he,c.mul_re]
 have hR:c.re (z-w)=c.re z-c.re w:=re_sub c z w
 have hM:c.im (z-w)=c.im z-c.im w:=im_sub c z w
 change (2*(c.re z*c.re u⁻¹-c.im z*c.im u⁻¹)-1)*normSq c u=normSq c z-normSq c w
 have hN:normSq c u=c.re u*c.re u+c.im u*c.im u:=rfl
 change c.re u=c.re z-c.re w at hR
 change c.im u=c.im z-c.im w at hM
 unfold normSq at *
 grind
theorem normSq_pow (c:Coords K F)(z:F)(n:Nat):normSq c (z^n)=(normSq c z)^n:=by
 induction n with
 |zero=>rw[Semiring.pow_zero,Semiring.pow_zero,normSq_one]
 |succ n ih=>rw[Semiring.pow_succ,normSq_mul,ih,Semiring.pow_succ]
theorem pow_nonnegK (a:K)(ha:0≤a)(n:Nat):0≤a^n:=by
 induction n with
 |zero=>rw[Semiring.pow_zero];grind
 |succ n ih=>rw[Semiring.pow_succ];exact OrderedRing.mul_nonneg ih ha
theorem pow_lt_oneK (a:K)(ha:0≤a)(hb:a<1)(n:Nat)(hn:0<n):a^n<1:=by
 induction n with
 |zero=>omega
 |succ n ih=>
   rw[Semiring.pow_succ]
   by_cases h:n=0
   · subst n;rw[Semiring.pow_zero];grind
   · have hp:=ih (by omega)
     have h1:=OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt hp) ha
     grind
theorem pow_gt_oneK (a:K)(ha:1<a)(n:Nat)(hn:0<n):1<a^n:=by
 induction n with
 |zero=>omega
 |succ n ih=>
   rw[Semiring.pow_succ]
   by_cases h:n=0
   · subst n;rw[Semiring.pow_zero];grind
   · have hp:=ih (by omega)
     have h1:=OrderedRing.mul_lt_mul_of_pos_right hp (show 0<a by grind)
     grind
theorem normSq_root_unity (c:Coords K F)(z:F)(n:Nat)(hn:0<n)(h:z^n=1):normSq c z=1:=by
 have he:=congrArg (normSq c) h
 rw[normSq_pow,normSq_one] at he
 by_cases h1:normSq c z=1
 · exact h1
 · exfalso
   by_cases h2:normSq c z<1
   · have h3:=pow_lt_oneK (normSq c z) (normSq_nonneg c z) h2 n hn
     grind
   · have h3:=pow_gt_oneK (normSq c z) (by grind) n hn
     grind
theorem geom_exact (m:Nat)(hm:0<m):exactDegree (geomPoly (F:=F) m) (m-1):=by
 refine ⟨?_,?_⟩
 · intro i hi
   unfold geomPoly
   rw[if_neg (by omega)]
 · unfold geomPoly
   rw[if_pos (by omega)]
   grind
theorem geom_lead (m:Nat)(hm:0<m):geomPoly (F:=F) m (m-1)=1:=by unfold geomPoly;rw[if_pos (by omega)]
theorem geom_deriv (m:Nat)(hm:0<m)(z:F):derivEval (geomPoly m) (m-1) z=geomD m z:=by
 unfold derivEval geomD weightedGeom
 apply pre_congr_local
 intro i hi
 unfold geomPoly
 rw[if_pos (by omega)]
 grind
theorem log_derivative (rs:List F)(z:F)(hz:z∉rs):
 derivEval (rootPoly rs) rs.length z/evalPoly (rootPoly rs) rs.length z=sumOn rs (fun a=>(z-a)⁻¹):=by
 induction rs with
 |nil=>
   change pre (fun i=>((i:F)+1)*rootPoly ([]:List F) (i+1)*z^i) 0/evalPoly (rootPoly ([]:List F)) 0 z=0
   change (0:F)/_=0
   grind
 |cons a rs ih=>
   have hz1:z≠a:=fun h=>hz (h ▸ List.mem_cons_self)
   have hz2:z∉rs:=fun h=>hz (List.mem_cons_of_mem _ h)
   have hN:evalPoly (rootPoly rs) rs.length z≠0:=fun h=>hz2 ((eval_root_zero_iff rs z).mp h)
   have hd:z-a≠0:=by grind
   change derivEval (mulRoot a (rootPoly rs)) (rs.length+1) z/evalPoly (mulRoot a (rootPoly rs)) (rs.length+1) z=
      (z-a)⁻¹+sumOn rs (fun a=>(z-a)⁻¹)
   rw[deriv_eval_mulRoot a _ _ z (root_poly_bound rs),eval_mulRoot a _ _ z (root_poly_bound rs),←ih hz2]
   grind
theorem sumOn_scale_left {X:Type}(xs:List X)(a:F)(f:X→F):
 sumOn xs (fun x=>a*f x)=a*sumOn xs f:=by
 induction xs with
 |nil=>change (0:F)=a*0;grind
 |cons x xs ih=>change a*f x+sumOn xs (fun x=>a*f x)=a*(f x+sumOn xs f);rw[ih];grind
theorem sumOn_re (c:Coords K F)(rs:List F)(f:F→F):c.re (sumOn rs f)=sumOn rs (fun x=>c.re (f x)):=by
 induction rs with
 |nil=>exact c.zero_re
 |cons a rs ih=>change c.re (f a+sumOn rs f)=c.re (f a)+sumOn rs (fun x=>c.re (f x));rw[c.add_re,ih]
theorem sumOn_positive {X:Type}(xs:List X)(hN:xs≠[])(f:X→K)(h:∀x,x∈xs→0<f x):0<sumOn xs f:=by
 induction xs with
 |nil=>contradiction
 |cons a xs ih=>
   have ha:=h a List.mem_cons_self
   change 0<f a+sumOn xs f
   by_cases he:xs=[]
   · subst xs;change 0<f a+0;grind
   · have hR:=ih he (fun x hx=>h x (List.mem_cons_of_mem _ hx))
     grind
end KenyonUnitCircleAlgebra
#print axioms KenyonUnitCircleAlgebra.real_ratio_identity
#print axioms KenyonUnitCircleAlgebra.normSq_root_unity
#print axioms KenyonUnitCircleAlgebra.log_derivative

