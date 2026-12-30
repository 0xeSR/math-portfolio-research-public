import Std
namespace ThermalPoly
open Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def eval (x:K):List K→K
 |[]=>0
 |a::p=>a+x*eval x p
def add : List K→List K→List K
 |[],q=>q
 |p,[]=>p
 |a::p,b::q=>(a+b)::add p q
def scale (a:K)(p:List K):List K:=p.map (fun x=>a*x)
def mul : List K→List K→List K
 |[],_=>[]
 |a::p,q=>add (scale a q) (0::mul p q)
theorem eval_add (x:K)(p q:List K):eval x (add p q)=eval x p+eval x q:=by
 induction p generalizing q with
 |nil=>simp[add,eval];grind
 |cons a p ih=>
   cases q with
   |nil=>simp[add,eval];grind
   |cons b q=>simp only[add,eval,ih];grind
theorem eval_scale (x a:K)(p:List K):eval x (scale a p)=a*eval x p:=by
 induction p with
 |nil=>simp[scale,eval];grind
 |cons b p ih=>
   change a*b+x*eval x (scale a p)=a*(b+x*eval x p)
   rw[ih];grind
theorem eval_mul (x:K)(p q:List K):eval x (mul p q)=eval x p*eval x q:=by
 induction p with
 |nil=>simp[mul,eval];grind
 |cons a p ih=>rw[mul,eval_add,eval_scale];simp only[eval,ih];grind
theorem eval_zero_cons (x:K)(p:List K):eval x (0::p)=x*eval x p:=by simp only[eval];grind
theorem eval_const (x a:K):eval x [a]=a:=by simp[eval];grind
theorem eval_linear (x a b:K):eval x [a,b]=a+x*b:=by simp[eval];grind
noncomputable def mag (x:K):K:=open Classical in if x<0 then -x else x
theorem mag_bounds (x:K):0≤mag x∧-mag x≤x∧x≤mag x:=by unfold mag;split<;>grind
theorem mag_pos (x:K)(h:x≠0):0<mag x:=by unfold mag;split<;>grind
noncomputable def coeffBound : List K→K
 |[]=>0
 |a::r=>mag a+coeffBound r
theorem coeffBound_nonneg (p:List K):0≤coeffBound p:=by
 induction p with
 |nil=>simp[coeffBound]
 |cons a p ih=>have h:=(mag_bounds a).1;rw[coeffBound];grind
theorem eval_bounds (p:List K)(t:K)(ht:0≤t)(ht1:t≤1):
 -coeffBound p≤eval t p∧eval t p≤coeffBound p:=by
 induction p with
 |nil=>simp[coeffBound,eval];grind
 |cons a p ih=>
   have hB:=coeffBound_nonneg p
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left ih.1 ht
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left ih.2 ht
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right ht1 hB
   have hA:=mag_bounds a
   rw[coeffBound,eval]
   grind
theorem small_positive_window (a b:K)(ha:0<a)(hb:0<b):
 ∃e:K,0<e∧e≤a∧e≤b:=by
 by_cases h:a≤b
 · exact ⟨a,ha,Std.le_refl _,h⟩
 · exact ⟨b,hb,by grind,Std.le_refl _⟩
theorem polynomial_nonzero_near_zero (p:List K)(h:∃u:K,eval u p≠0):
 ∃e:K,0<e∧∀t:K,0<t→t<e→eval t p≠0:=by
 induction p with
 |nil=>obtain ⟨u,hu⟩:=h;exact False.elim (hu rfl)
 |cons a p ih=>
   by_cases ha:a=0
   · subst a
     have hp:∃u:K,eval u p≠0:=by
       obtain ⟨u,hu⟩:=h
       refine ⟨u,?_⟩
       intro h0
       apply hu
       rw[eval_zero_cons,h0]
       grind
     obtain ⟨e,he,hp'⟩:=ih hp
     refine ⟨e,he,?_⟩
     intro t ht hte
     rw[eval_zero_cons]
     have hn:=hp' t ht hte
     grind
   · let B:=coeffBound p
     have hB:0≤B:=coeffBound_nonneg p
     have haM:0<mag a:=mag_pos a ha
     have hDen:0<B+1:=by grind
     have hr:0<mag a/(B+1):=by
       rw[Field.div_eq_mul_inv]
       exact OrderedRing.mul_pos haM (Field.IsOrdered.inv_pos_iff.mpr hDen)
     obtain ⟨e,he,he1,her⟩:=small_positive_window (1:K) (mag a/(B+1)) (by grind) hr
     refine ⟨e,he,?_⟩
     intro t ht hte hzero
     have ht1:t≤1:=by grind
     have hab:=eval_bounds p t (Std.le_of_lt ht) ht1
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left hab.1 (Std.le_of_lt ht)
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left hab.2 (Std.le_of_lt ht)
     have htR:t<mag a/(B+1):=by grind
     have hm:=OrderedRing.mul_lt_mul_of_pos_right htR hDen
     have heq:mag a/(B+1)*(B+1)=mag a:=by grind
     rw[heq] at hm
     have hT:t*B<mag a:=by grind
     rw[eval] at hzero
     unfold mag at hT
     split at hT <;> grind
end ThermalPoly
#print axioms ThermalPoly.eval_mul
#print axioms ThermalPoly.polynomial_nonzero_near_zero

