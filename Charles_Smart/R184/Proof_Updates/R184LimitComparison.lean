import Std
namespace R184LimitComparison
open Lean.Grind
set_option maxHeartbeats 0
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast

theorem sq_nonneg (x:K):0≤x*x:=by
 by_cases h:0≤x
 · exact OrderedRing.mul_nonneg h h
 · have hn:0≤ -x:=by grind
   have h0:=OrderedRing.mul_nonneg hn hn
   grind

theorem sq_pos (x:K)(h:x≠0):0<x*x:=by
 by_cases hp:0<x
 · exact OrderedRing.mul_pos hp hp
 · have hn:0< -x:=by grind
   have hh:=OrderedRing.mul_pos hn hn
   grind

-- Elementary positive-definite criterion, with no analytic assumptions.
theorem quadratic_pos (a b c x y:K)(ha:0<a)(hd:0<a*c-b*b)(hne:x≠0∨y≠0):
 0<a*x*x+2*b*x*y+c*y*y:=by
 have hi:=sq_nonneg (a*x+b*y)
 have hy:=sq_nonneg y
 by_cases h0:y=0
 · have hx:x≠0:=by grind
   have hp:=OrderedRing.mul_pos ha (sq_pos x hx)
   rw [h0]
   grind
 · have hy2:=sq_pos y h0
   have hc:=OrderedRing.mul_pos hd hy2
   have ht:0<a*(a*x*x+2*b*x*y+c*y*y):=by grind
   by_cases hn : 0<a*x*x+2*b*x*y+c*y*y
   · exact hn
   · have hle: a*x*x+2*b*x*y+c*y*y≤0:=by grind
     have hp:=OrderedRing.mul_le_mul_of_nonneg_left hle (Std.le_of_lt ha)
     grind

-- In the w,e basis, rank-one dominator diag(d,0) exceeds the sequence
-- error [[u,v],[v,t]] strictly when r=1/k is sufficiently small.
theorem strict_domination (d c C r u v t x y:K)
 (hd:0<d)(hc:0<c)(hC:0≤C)(hr:0<r)
 (hu:u≤d/2)(hv1: -C*r≤v)(hv2:v≤C*r)
 (ht:t≤ -c*r)(hsmall:C*C*r<d*c/2)(hne:x≠0∨y≠0):
 0<(d-u)*x*x-2*v*x*y-t*y*y:=by
 have ha:0<d-u:=by grind
 have hrC:=OrderedRing.mul_nonneg hC (Std.le_of_lt hr)
 have hvs: v*v≤(C*r)*(C*r):=by
   have hprod:=OrderedRing.mul_nonneg (show 0≤C*r-v by grind) (show 0≤C*r+v by grind)
   grind
 have ht0:0≤ -t:=by
   have hh:=OrderedRing.mul_pos hc hr
   grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show d/2≤d-u by grind) ht0
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show c*r≤ -t by grind) (show 0≤d/2 by grind)
 have h3:=OrderedRing.mul_lt_mul_of_pos_right hsmall hr
 have hdet:0<(d-u)*(-t)-(-v)*(-v):=by grind
 have hp:=quadratic_pos (d-u) (-v) (-t) x y ha hdet hne
 grind

-- Fourier coefficient comparison: if z and w are the two complex
-- amplitudes of opposite frequencies, constant squared modulus forces
-- their cross product to vanish. This real-coordinate algebra is all
-- that is needed after the unit-circle density argument.
theorem oppositeAmplitudes (a b c d:K)
 (hre:a*c+b*d=0)(him:b*c-a*d=0):
 (a=0∧b=0)∨(c=0∧d=0):=by
 have hsq: (a*a+b*b)*(c*c+d*d)=0:=by
   have h1: (a*c+b*d)*(a*c+b*d)=0:=by rw[hre];grind
   have h2: (b*c-a*d)*(b*c-a*d)=0:=by rw[him];grind
   grind
 by_cases hab:a=0∧b=0
 · exact Or.inl hab
 · apply Or.inr
   have hp:0<a*a+b*b:=by
     by_cases ha:a=0
     · have hb:b≠0:=by grind
       have h:=sq_pos b hb
       rw [ha]
       grind
     · have h:=sq_pos a ha
       have h':=sq_nonneg b
       grind
   by_cases hcd : c=0 ∧ d=0
   · exact hcd
   · have hq:0<c*c+d*d:=by
       by_cases hc:c=0
       · have hd:d≠0:=by grind
         have h:=sq_pos d hd
         rw [hc]
         grind
       · have h:=sq_pos c hc
         have h':=sq_nonneg d
         grind
     have hh:=OrderedRing.mul_pos hp hq
     grind

#print axioms quadratic_pos
#print axioms strict_domination
#print axioms oppositeAmplitudes
end R184LimitComparison
