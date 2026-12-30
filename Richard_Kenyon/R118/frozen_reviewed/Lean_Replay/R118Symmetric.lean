import R118RimGraph
namespace R118Symmetric
open Lean.Grind R04PauliOperator R118Elimination R118Degree R118RimGraph
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
def geom (m:Nat)(z:F):F:=pre (fun i=>z^i) m
def symG (m:Nat)(z:F):F:=pre (fun i=>(2*(i:F)-((m:F)-1))*z^i) m
def symH (m:Nat)(z:F):F:=pre (fun i=>((i:F)+1)*((m:F)-1-(i:F))*z^i) m
def weightedGeom (m:Nat)(z:F):F:=pre (fun i=>((i:F)+1)*z^i) m
theorem geom_succ (m:Nat)(z:F):geom (m+1) z=geom m z+z^m:=rfl
theorem geom_telescopes (m:Nat)(z:F):(1-z)*geom m z=1-z^m:=by
 induction m with
 | zero=>change (1-z)*0=1-z^0;rw[Semiring.pow_zero];grind
 | succ m ih=>rw[geom_succ,Semiring.pow_succ];grind
theorem weighted_geom_identity (m:Nat)(z:F):(z-1)*weightedGeom m z=(m:F)*z^m-geom m z:=by
 induction m with
 | zero=>change (z-1)*0=((0:Nat):F)*z^0-0;rw[Semiring.natCast_zero];grind
 | succ m ih=>
   unfold weightedGeom at *
   rw[prefix_succ,Semiring.natCast_succ,Semiring.pow_succ,geom_succ]
   grind
theorem symG_succ (m:Nat)(z:F):symG (m+1) z=symG m z-geom m z+(m:F)*z^m:=by
 unfold symG geom
 rw[prefix_succ,Semiring.natCast_succ]
 have he:(fun i:Nat=>(2*(i:F)-(((m:F)+1)-1))*z^i)=
  (fun i:Nat=>(2*(i:F)-((m:F)-1))*z^i-z^i):=by funext i;grind
 rw[he,prefix_sub];grind
theorem symH_succ (m:Nat)(z:F):symH (m+1) z=symH m z+weightedGeom m z:=by
 unfold symH weightedGeom
 rw[prefix_succ,Semiring.natCast_succ]
 have he:(fun i:Nat=>((i:F)+1)*(((m:F)+1)-1-(i:F))*z^i)=
  (fun i:Nat=>((i:F)+1)*((m:F)-1-(i:F))*z^i+((i:F)+1)*z^i):=by funext i;grind
 rw[he,prefix_linear]
 grind
theorem symG_factor (m:Nat)(z:F):symG m z=(z-1)*symH m z:=by
 induction m with
 | zero=>change (0:F)=(z-1)*0;grind
 | succ m ih=>rw[symG_succ,ih,symH_succ];have h:=weighted_geom_identity m z;grind
theorem symG_rational_identity (m:Nat)(z:F):
 (1-z)*(1-z)*symG m z=
 ((m:F)+1)*z-((m:F)-1)-((m:F)+1)*z^m+((m:F)-1)*z^(m+1):=by
 induction m with
 | zero=>
   change (1-z)*(1-z)*0=(((0:Nat):F)+1)*z-(((0:Nat):F)-1)-(((0:Nat):F)+1)*z^0+(((0:Nat):F)-1)*z^(0+1)
   rw[Semiring.natCast_zero,Semiring.pow_zero,Semiring.pow_one];grind
 | succ m ih=>
   rw[symG_succ,Semiring.natCast_succ,Semiring.pow_succ,Semiring.pow_succ]
   have hg:=geom_telescopes m z
   rw[Semiring.pow_succ] at ih
   grind
theorem symG_one (m:Nat):symG (F:=F) m 1=0:=by rw[symG_factor];grind
def geomPoly (m:Nat):PolyCoeff F:=fun i=>if i<m then 1 else 0
def gPoly (m:Nat):PolyCoeff F:=fun i=>if i<m then 2*(i:F)-((m:F)-1) else 0
theorem g_degree_bound (m:Nat)(hm:0<m):degreeBound (gPoly (F:=F) m) (m-1):=by intro i hi;unfold gPoly;rw[if_neg (by omega)]
theorem g_leading (m:Nat)(hm:0<m):gPoly (F:=F) m (m-1)=((m:F)-1):=by
 unfold gPoly
 rw[if_pos (by omega)]
 have he:m=(m-1)+1:=by omega
 have hcast:((m-1:Nat):F)+1=(m:F):=by
   rw[←Semiring.natCast_succ]
   exact congrArg (fun x:Nat=>(x:F)) he.symm
 grind
theorem g_exact_degree (m:Nat)(hm:0<m)(hn:(m:F)-1≠0):exactDegree (gPoly (F:=F) m) (m-1):=
 ⟨g_degree_bound m hm,by rw[g_leading m hm];exact hn⟩
theorem eval_geom_poly (m:Nat)(hm:0<m)(z:F):evalPoly (geomPoly m) (m-1) z=geom m z:=by
 unfold evalPoly geom
 have he:m-1+1=m:=by omega
 rw[he,prefix_range,prefix_range]
 apply sumOn_congr
 intro i hi;unfold geomPoly;rw[if_pos (List.mem_range.mp hi)];grind
theorem eval_g_poly (m:Nat)(hm:0<m)(z:F):evalPoly (gPoly m) (m-1) z=symG m z:=by
 unfold evalPoly symG
 have he:m-1+1=m:=by omega
 rw[he,prefix_range,prefix_range]
 apply sumOn_congr
 intro i hi;unfold gPoly;rw[if_pos (List.mem_range.mp hi)]
theorem neg_pow_parity (x:F)(m:Nat):(-x)^m=(if m%2=0 then x^m else -(x^m)):=by
 induction m with
 | zero=>rw[Semiring.pow_zero];simp;rw[Semiring.pow_zero]
 | succ m ih=>
   rw[Semiring.pow_succ,ih]
   by_cases h:m%2=0
   · rw[if_pos h,if_neg (by omega),Semiring.pow_succ];grind
   · rw[if_neg h,if_pos (by omega),Semiring.pow_succ];grind
section Ordered
variable [LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
theorem pos_natCast (m:Nat)(hm:0<m):0<(m:F):=by
 cases m with
 | zero=>omega
 | succ m=>
   have hh:∀k:Nat,0≤(k:F):=by
     intro k;induction k with
     | zero=>rw[Semiring.natCast_zero];grind
     | succ k ih=>rw[Semiring.natCast_succ];grind
   rw[Semiring.natCast_succ]
   have h:=hh m;grind
theorem nonneg_natCast (m:Nat):0≤(m:F):=by
 cases m with
 | zero=>rw[Semiring.natCast_zero];grind
 | succ m=>have h:=pos_natCast (F:=F) (m+1) (by omega);grind
theorem ordered_pow_pos (z:F)(hz:0<z)(m:Nat):0<z^m:=by
 induction m with
 | zero=>rw[Semiring.pow_zero];grind
 | succ m ih=>rw[Semiring.pow_succ];exact OrderedRing.mul_pos ih hz
theorem ordered_pow_nonneg (z:F)(hz:0≤z)(m:Nat):0≤z^m:=by
 induction m with
 | zero=>rw[Semiring.pow_zero];grind
 | succ m ih=>rw[Semiring.pow_succ];exact OrderedRing.mul_nonneg ih hz
theorem sum_all_nonnegative {α:Type}(l:List α)(f:α→F)(h:∀x,x∈l→0≤f x):0≤sumOn l f:=by
 induction l with
 | nil=>change 0≤(0:F);grind
 | cons y ys ih=>rw[sumOn];have h1:=h y (by simp);have h2:=ih (fun x hx=>h x (by simp[hx]));grind
theorem sum_pos_head {α:Type}(l:List α)(f:α→F)(a:α)(ha:a∈l)(h:∀x,x∈l→0≤f x)(hp:0<f a):0<sumOn l f:=by
 induction l with
 | nil=>cases ha
 | cons x xs ih=>
   rw[sumOn]
   rcases List.mem_cons.mp ha with he|he
   · subst x
     have hh:0≤sumOn xs f:=sum_all_nonnegative xs f (fun x hx=>h x (by simp[hx]))
     grind
   · have hh:=ih he (fun y hy=>h y (by simp[hy]))
     have h1:=h x (by simp)
     grind
theorem symH_positive (m:Nat)(hm:2≤m)(z:F)(hz:0<z):0<symH m z:=by
 unfold symH
 rw[prefix_range]
 apply sum_pos_head _ _ 0 (List.mem_range.mpr (by omega))
 · intro i hi
   have him:=List.mem_range.mp hi
   have he:i+(m-1-i)=m-1:=by omega
   have hm':m-1+1=m:=by omega
   have hcast:((i:F)+((m-1-i:Nat):F)+1)=(m:F):=by
     rw[←Semiring.natCast_add,←Semiring.natCast_succ,he,hm']
   have h1:0≤(i:F)+1:=by have h:=nonneg_natCast (F:=F) i;grind
   have h2:0≤(m:F)-1-(i:F):=by have h:=nonneg_natCast (F:=F) (m-1-i);grind
   have h3:=ordered_pow_nonneg z (by grind) i
   exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h1 h2) h3
 · have h1:0<((m-1:Nat):F):=pos_natCast _ (by omega)
   have hcast:((m-1:Nat):F)+1=(m:F):=by rw[←Semiring.natCast_succ,show m-1+1=m by omega]
   rw[Semiring.natCast_zero,Semiring.pow_zero]
   grind
theorem positive_real_root_unique (m:Nat)(hm:2≤m)(z:F)(hz:0<z):symG m z=0↔z=1:=by
 rw[symG_factor]
 have h:=symH_positive m hm z hz
 constructor
 · intro he
   have hn:symH m z≠0:=by grind
   have hh:=congrArg (fun x=>x*(symH m z)⁻¹) he
   grind
 · intro he;rw[he];grind
theorem powers_step_small (x:F)(hx:0<x)(h1:x<1)(m:Nat):x^(m+1)<x^m:=by
 have hp:=ordered_pow_pos x hx m
 have hh:0<(1-x)*x^m:=OrderedRing.mul_pos (by grind) hp
 rw[Semiring.pow_succ];grind
theorem powers_step_large (x:F)(h1:1<x)(m:Nat):x^m<x^(m+1):=by
 have hp:=ordered_pow_pos x (by grind) m
 have hh:0<(x-1)*x^m:=OrderedRing.mul_pos (by grind) hp
 rw[Semiring.pow_succ];grind
theorem powers_small_lt_x (x:F)(hx:0<x)(h1:x<1)(m:Nat)(hm:2≤m):x^m<x:=by
 induction m with
 | zero=>omega
 | succ m ih=>
   by_cases h:m=1
   · subst m;have hh:=powers_step_small x hx h1 1;rw[Semiring.pow_one] at hh;exact hh
   · have hh:=powers_step_small x hx h1 m
     have he:=ih (by omega)
     grind
theorem powers_large_gt_x (x:F)(h1:1<x)(m:Nat)(hm:2≤m):x<x^m:=by
 induction m with
 | zero=>omega
 | succ m ih=>
   by_cases h:m=1
   · subst m;have hh:=powers_step_large x h1 1;rw[Semiring.pow_one] at hh;exact hh
   · have hh:=powers_step_large x h1 m
     have he:=ih (by omega)
     grind
theorem negative_root_even_none (m:Nat)(hm:2≤m)(he:m%2=0)(x:F)(hx:0<x):symG m (-x)≠0:=by
 intro hg
 have hcast:0<(m:F)-1:=by
   have h1:0<((m-1:Nat):F):=pos_natCast _ (by omega)
   have hh:((m-1:Nat):F)+1=(m:F):=by
     rw[←Semiring.natCast_succ]
     exact congrArg (fun x:Nat=>(x:F)) (by omega)
   grind
 have hc2:0<(m:F)+1:=by have hh:=pos_natCast (F:=F) m (by omega);grind
 have hh:=symG_rational_identity m (-x)
 rw[neg_pow_parity x m,if_pos he,neg_pow_parity x (m+1),if_neg (by omega),hg] at hh
 have hp:=ordered_pow_pos x hx m
 have hp2:=ordered_pow_pos x hx (m+1)
 have h1:=OrderedRing.mul_pos hc2 hx
 have h2:=OrderedRing.mul_pos hc2 hp
 have h3:=OrderedRing.mul_pos hcast hp2
 grind
theorem negative_root_odd_unique (m:Nat)(hm:2≤m)(he:m%2=1)(x:F)(hx:0<x):symG m (-x)=0↔x=1:=by
 have hcast:0<(m:F)-1:=by
   have h1:0<((m-1:Nat):F):=pos_natCast _ (by omega)
   have hh:((m-1:Nat):F)+1=(m:F):=by
     rw[←Semiring.natCast_succ]
     exact congrArg (fun x:Nat=>(x:F)) (by omega)
   grind
 have hc2:0<(m:F)+1:=by have hh:=pos_natCast (F:=F) m (by omega);grind
 have hh:=symG_rational_identity m (-x)
 rw[neg_pow_parity x m,if_neg (by omega),neg_pow_parity x (m+1),if_pos (by omega)] at hh
 constructor
 · intro hg
   rw[hg] at hh
   by_cases h:x=1
   · exact h
   · by_cases h1:x<1
     · have hpx:=powers_small_lt_x x hx h1 m hm
       have hp1:=powers_small_lt_x x hx h1 (m+1) (by omega)
       have hpos1:0<((m:F)+1)*(x-x^m):=OrderedRing.mul_pos hc2 (by grind)
       have hpos2:0<((m:F)-1)*(1-x^(m+1)):=OrderedRing.mul_pos hcast (by grind)
       grind
     · have h1':1<x:=by grind
       have hpx:=powers_large_gt_x x h1' m hm
       have hp1:=powers_large_gt_x x h1' (m+1) (by omega)
       have hpos1:0<((m:F)+1)*(x^m-x):=OrderedRing.mul_pos hc2 (by grind)
       have hpos2:0<((m:F)-1)*(x^(m+1)-1):=OrderedRing.mul_pos hcast (by grind)
       grind
 · intro h
   subst x
   have hpow:∀n:Nat,(1:F)^n=1:=by intro n;induction n with
     | zero=>rw[Semiring.pow_zero]
     | succ n ih=>rw[Semiring.pow_succ,ih];grind
   rw[hpow,hpow] at hh
   have htwo:(2:F)≠0:=by grind
   grind
theorem zero_not_root (m:Nat)(hm:2≤m):symG (F:=F) m 0≠0:=by
 have hz:=symG_rational_identity m (0:F)
 have hpow:∀n:Nat,0<n→(0:F)^n=0:=by
   intro n hn
   cases n with
   | zero=>omega
   | succ n=>rw[Semiring.pow_succ];grind
 rw[hpow m (by omega),hpow (m+1) (by omega)] at hz
 have hcast:0<(m:F)-1:=by
   have h1:0<((m-1:Nat):F):=pos_natCast _ (by omega)
   have hh:((m-1:Nat):F)+1=(m:F):=by
     rw[←Semiring.natCast_succ]
     exact congrArg (fun x:Nat=>(x:F)) (by omega)
   grind
 grind
theorem all_real_roots_exact (m:Nat)(hm:2≤m)(z:F):symG m z=0↔z=1∨(z= -1∧m%2=1):=by
 constructor
 · intro hg
   by_cases hz:0<z
   · exact Or.inl ((positive_real_root_unique m hm z hz).mp hg)
   · by_cases hz0:z=0
     · subst z;exact False.elim (zero_not_root m hm hg)
     · have hn:0< -z:=by grind
       have he:z= -(-z):=by grind
       rw[he] at hg
       by_cases hpar:m%2=0
       · exact False.elim (negative_root_even_none m hm hpar (-z) hn hg)
       · have hp:m%2=1:=by omega
         have hh: -z=1:=(negative_root_odd_unique m hm hp (-z) hn).mp hg
         exact Or.inr ⟨by grind,hp⟩
 · rintro (h|⟨h,hpar⟩)
   · rw[h];exact symG_one m
   · rw[h];exact (negative_root_odd_unique m hm hpar 1 (by grind)).mpr rfl
end Ordered
#print axioms all_real_roots_exact
#print axioms g_exact_degree
#print axioms positive_real_root_unique
#print axioms symG_rational_identity
end R118Symmetric

