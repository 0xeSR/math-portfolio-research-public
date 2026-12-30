import R04ErasureRank
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R04DyadicChord
open Lean.Grind
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
local instance : NatCast F := Semiring.natCast
def dyadic (k:Nat):F:=(1/2:F)^k
theorem dyadic_zero : dyadic (F:=F) 0=1:=by unfold dyadic;grind
theorem dyadic_succ (k:Nat):dyadic (F:=F) (k+1)=dyadic k/2:=by unfold dyadic;rw[Semiring.pow_succ];grind
theorem dyadic_nonnegative (k:Nat):0≤dyadic (F:=F) k:=by
 induction k with
 |zero=>rw[dyadic_zero];grind
 |succ k ih=>rw[dyadic_succ];grind
theorem dyadic_decreasing (k m:Nat)(h:k≤m):dyadic (F:=F) m≤dyadic k:=by
 induction m with
 |zero=>
   have hk:k=0:=by omega
   rw[hk]
   grind
 |succ m ih=>
   by_cases hh:k≤m
   · have h1:=ih hh
     have h2:=dyadic_nonnegative (F:=F) m
     rw[dyadic_succ]
     grind
   · have hk:k=m+1:=by omega
     subst k;grind
theorem dyadic_geom_lower (k:Nat):(k:F)*(dyadic k/2)≤1-dyadic (F:=F) k:=by
 induction k with
 |zero=>rw[dyadic_zero];grind
 |succ k ih=>
   have h0:=dyadic_nonnegative (F:=F) k
   have hk:((k+1:Nat):F)=(k:F)+1:=by grind
   rw[dyadic_succ,hk]
   have h1:(k:F)*dyadic k≥0:=OrderedRing.mul_nonneg OrderedRing.natCast_nonneg h0
   grind
theorem dyadic_chord (m k:Nat)(h:k≤m):
 (m:F)*(1-dyadic k)≥(k:F)*(1-dyadic (F:=F) m):=by
 induction m with
 |zero=>
   have hk:k=0:=by omega
   rw[hk]
   grind
 |succ m ih=>
   by_cases hh:k≤m
   · have hi:=ih hh
     have hd:=dyadic_decreasing (F:=F) k m hh
     have hgeo:=dyadic_geom_lower (F:=F) k
     have hk:((m+1:Nat):F)=(m:F)+1:=by grind
     have hc:0≤(k:F):=by grind
     have hAux:(k:F)*(dyadic m/2)≤(k:F)*(dyadic k/2):=OrderedRing.mul_le_mul_of_nonneg_left (by grind) hc
     rw[hk,dyadic_succ]
     grind
   · have hk:k=m+1:=by omega
     subst k
     grind
#print axioms dyadic_zero
#print axioms dyadic_succ
#print axioms dyadic_nonnegative
#print axioms dyadic_decreasing
#print axioms dyadic_geom_lower
#print axioms dyadic_chord
end R04DyadicChord
