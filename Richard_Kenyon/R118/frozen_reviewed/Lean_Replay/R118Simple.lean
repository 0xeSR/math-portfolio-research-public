import R118SymmetricInverse
namespace R118Simple
open Lean.Grind R04PauliOperator R118Elimination R118Degree R118RimGraph R118Symmetric R118SymmetricInverse
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
def symGD (m:Nat)(z:F):F:=pre (fun i=>((i:F)+1)*(2*((i:F)+1)-((m:F)-1))*z^i) (m-1)
def derivCoeff (p:PolyCoeff F):PolyCoeff F:=fun i=>((i:F)+1)*p (i+1)
theorem eval_g_derivative (m:Nat)(hm:2≤m)(z:F):evalPoly (derivCoeff (gPoly m)) (m-2) z=symGD m z:=by
 unfold evalPoly symGD
 have he:m-2+1=m-1:=by omega
 rw[he,prefix_range,prefix_range]
 apply sumOn_congr
 intro i hi
 unfold derivCoeff gPoly
 rw[if_pos (by have h:=List.mem_range.mp hi;omega),Semiring.natCast_succ]
theorem symGD_succ (m:Nat)(hm:0<m)(z:F):
 symGD (m+1) z=symGD m z-geomD m z+(m:F)*(m:F)*z^(m-1):=by
 unfold symGD geomD weightedGeom
 have h1:m+1-1=m:=by omega
 have h2:m=(m-1)+1:=by omega
 rw[h1]
 have hcast:((m-1:Nat):F)+1=(m:F):=by
   rw[←Semiring.natCast_succ]
   exact congrArg (fun x:Nat=>(x:F)) h2.symm
 have he:∀a:Nat→F,pre a m=pre a (m-1)+a (m-1):=by
   intro a;exact congrArg (pre a) h2 |>.trans (prefix_succ a (m-1))
 rw[he]
 rw[Semiring.natCast_succ,hcast]
 have hf:(fun i:Nat=>((i:F)+1)*(2*((i:F)+1)-(((m:F)+1)-1))*z^i)=
 (fun i:Nat=>((i:F)+1)*(2*((i:F)+1)-((m:F)-1))*z^i-((i:F)+1)*z^i):=by funext i;grind
 rw[hf,prefix_sub];grind
theorem derivative_rational_identity (m:Nat)(z:F):
 (1-z)*(1-z)*symGD m z-2*(1-z)*symG m z=
 ((m:F)+1)*(1-(m:F)*z^(m-1)+((m:F)-1)*z^m):=by
 induction m with
 | zero=>
   change (1-z)*(1-z)*0-2*(1-z)*0=(((0:Nat):F)+1)*(1-((0:Nat):F)*z^(0-1)+(((0:Nat):F)-1)*z^0)
   rw[Semiring.natCast_zero,Semiring.pow_zero];grind
 | succ m ih=>
   by_cases hm:m=0
   · subst m
     change (1-z)*(1-z)*0-2*(1-z)*((0:F)+(2*((0:Nat):F)-(((1:Nat):F)-1))*z^0)=(((1:Nat):F)+1)*(1-((1:Nat):F)*z^(1-1)+(((1:Nat):F)-1)*z^1)
     rw[Semiring.natCast_zero,Semiring.natCast_succ,Semiring.natCast_zero,Semiring.pow_zero,Semiring.pow_one];grind
   · have hm':0<m:=by omega
     rw[symGD_succ m hm',symG_succ,Semiring.natCast_succ]
     have he:m+1-1=m:=by omega
     rw[he,Semiring.pow_succ]
     have hf:=geomD_standard m hm' z
     have hg:=geom_telescopes m z
     have hpow:=Semiring.pow_succ z (m-1)
     have hidx:m-1+1=m:=by omega
     rw[hidx] at hpow
     grind
theorem geomD_one (m:Nat)(hm:0<m)(h2:(2:F)≠0):
 geomD (F:=F) m 1=((m:F)-1)*(m:F)/2:=by
 unfold geomD weightedGeom
 have hp:∀k:Nat,(1:F)^k=1:=by intro k;induction k with
   | zero=>rw[Semiring.pow_zero]
   | succ k ih=>rw[Semiring.pow_succ,ih];grind
 have he:(fun i:Nat=>((i:F)+1)*(1:F)^i)=(fun i:Nat=>(i:F)+1):=by funext i;rw[hp];grind
 rw[he,prefix_linear,arith_pre _ h2,uniform_pre]
 have hcast:((m-1:Nat):F)+1=(m:F):=by
   rw[←Semiring.natCast_succ]
   exact congrArg (fun x:Nat=>(x:F)) (by omega)
 grind
theorem symGD_one (m:Nat)(h2:(2:F)≠0):
 (6:F)*symGD m 1=(m:F)*((m:F)-1)*((m:F)+1):=by
 induction m with
 | zero=>change (6:F)*0=((0:Nat):F)*(((0:Nat):F)-1)*(((0:Nat):F)+1);rw[Semiring.natCast_zero];grind
 | succ m ih=>
   by_cases hm:m=0
   · subst m
     change (6:F)*0=((1:Nat):F)*(((1:Nat):F)-1)*(((1:Nat):F)+1)
     rw[Semiring.natCast_succ,Semiring.natCast_zero];grind
   · rw[symGD_succ m (by omega),geomD_one m (by omega) h2,Semiring.natCast_succ]
     have hp:∀k:Nat,(1:F)^k=1:=by intro k;induction k with
       | zero=>rw[Semiring.pow_zero]
       | succ k ih=>rw[Semiring.pow_succ,ih];grind
     rw[hp];grind
theorem no_repeated_root_away_one (m:Nat)(hm:2≤m)(hcast:(m:F)≠0)(hcast1:(m:F)-1≠0)(hcast2:(m:F)+1≠0)
 (z:F)(hz:z≠1)(hg:symG m z=0):
 symGD m z≠0:=by
 intro hd
 have hN:=symG_rational_identity m z
 rw[hg] at hN
 have hD:=derivative_rational_identity m z
 rw[hd,hg] at hD
 have hD':1-(m:F)*z^(m-1)+((m:F)-1)*z^m=0:=by
   have hh:=congrArg (fun x=>x*((m:F)+1)⁻¹) hD
   grind
 have hzpow:=Semiring.pow_succ z (m-1)
 have he:m-1+1=m:=by omega
 rw[he] at hzpow
 have hnext:=Semiring.pow_succ z m
 have hA:((m:F)+1)*z-((m:F)-1)=z^m*(((m:F)+1)-((m:F)-1)*z):=by grind
 have hB:z=z^m*((m:F)-((m:F)-1)*z):=by
   have hh:=congrArg (fun x=>x*z) hD'
   grind
 have hfactor:(m:F)*((m:F)-1)*(z-1)*(z-1)=0:=by
   have hh:=congrArg (fun x=>x*((m:F)-((m:F)-1)*z)) hA
   have hh2:=congrArg (fun x=>x*(((m:F)+1)-((m:F)-1)*z)) hB
   grind
 have hz1:z-1≠0:=by grind
 have hh:=congrArg (fun x=>x*(m:F)⁻¹*((m:F)-1)⁻¹*(z-1)⁻¹*(z-1)⁻¹) hfactor
 grind
theorem g_all_roots_simple (m:Nat)(hm:2≤m)(hcast:(m:F)≠0)(hcast1:(m:F)-1≠0)(hcast2:(m:F)+1≠0)
 (h2:(2:F)≠0)(z:F)(hg:symG m z=0):symGD m z≠0:=by
 by_cases hz:z=1
 · subst z
   intro hd
   have h:=symGD_one (F:=F) m h2
   rw[hd] at h
   have hh:=congrArg (fun x=>x*(m:F)⁻¹*((m:F)-1)⁻¹*((m:F)+1)⁻¹) h
   grind
 · exact no_repeated_root_away_one m hm hcast hcast1 hcast2 z hz hg
theorem g_polynomial_simple (m:Nat)(hm:2≤m)(hcast:(m:F)≠0)(hcast1:(m:F)-1≠0)(hcast2:(m:F)+1≠0)
 (h2:(2:F)≠0)(z:F)(hg:evalPoly (gPoly m) (m-1) z=0):
 evalPoly (derivCoeff (gPoly m)) (m-2) z≠0:=by
 rw[eval_g_poly m (by omega)] at hg
 rw[eval_g_derivative m hm]
 exact g_all_roots_simple m hm hcast hcast1 hcast2 h2 z hg
#print axioms g_polynomial_simple
#print axioms g_all_roots_simple
#print axioms derivative_rational_identity
end R118Simple

