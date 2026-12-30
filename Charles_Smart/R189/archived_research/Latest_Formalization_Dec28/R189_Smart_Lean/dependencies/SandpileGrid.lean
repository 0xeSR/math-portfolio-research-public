import SandpileField
namespace SandpileGrid
open Lean.Grind SandpileField
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
local instance : IntCast K := Ring.intCast
def z (x:Int):K := (x:K)
theorem z_add (x y:Int):z (K:=K) (x+y)=z x+z y:=Ring.intCast_add x y
theorem z_sub (x y:Int):z (K:=K) (x-y)=z x-z y:=Ring.intCast_sub x y
theorem z_neg (x:Int):z (K:=K) (-x)= -z x:=Ring.intCast_neg x
theorem z_zero:z (K:=K) 0=0:=Ring.intCast_ofNat 0
theorem z_one:z (K:=K) 1=1:=Ring.intCast_ofNat 1
theorem z_le (x y:Int)(h:x≤y):z (K:=K) x≤z y:=by
 have hn:0≤y-x:=by omega
 have h1:=OrderedRing.nonneg_intCast_of_nonneg (R:=K) _ hn
 change 0≤z (y-x) at h1
 rw[z_sub] at h1;grind
theorem z_pos (x:Int)(h:0<x):0<z (K:=K) x:=OrderedRing.pos_intCast_of_pos x h
theorem z_nonneg (x:Int)(h:0≤x):0≤z (K:=K) x:=OrderedRing.nonneg_intCast_of_nonneg x h
theorem z_nonpos (x:Int)(h:x≤0):z (K:=K) x≤0:=OrderedRing.nonpos_intCast_of_nonpos x h
theorem z_ge_one (x:Int)(h:0<x):1≤z (K:=K) x:=by have hh:=z_le (K:=K) 1 x (by omega);rwa[z_one] at hh
theorem z_shift (x:Int):z (K:=K) (x+1)=z x+1:=by rw[z_add,z_one]
theorem z_unshift (x:Int):z (K:=K) (x-1)=z x-1:=by rw[z_sub,z_one]
def lap (u:Int→Int→K)(x y:Int):K:=u (x+1) y+u (x-1) y+u x (y+1)+u x (y-1)-4*u x y
def stable (s:Int→Int→K):Prop:=∃u:Int→Int→K,(∀x y,0≤u x y)∧∀x y,s x y+lap u x y≤1
def gp (a:K)(x y:Int):K:=phi a (z x) (z y)
def ray (k:K)(x y:Int):K:=if 0<x ∧ y=0 then k*z x else 0
def wedge (a m:K)(x y:Int):K:=if 0≤x ∧ mag (z y)≤a*z x then m else 0
theorem gp_lap (a:K)(x y:Int):lap (gp a) x y=lapR (phi a) (z x) (z y):=by
 unfold lap gp lapR;rw[z_shift,z_unshift,z_shift,z_unshift]
theorem gp_lap_off (a:K)(x y:Int)(ha:0≤a)(hy:y≠0):
 0≤lap (gp a) x y ∧ lap (gp a) x y≤1:=by
 rw[gp_lap]
 by_cases hp:0<y
 · exact lap_off_bounds a (z x) (z y) ha (z_ge_one y hp)
 · rw[←lap_even a (z x) (z y),←z_neg]
   exact lap_off_bounds a (z x) (z (-y)) ha (z_ge_one (-y) (by omega))
theorem gp_lap_upper (a:K)(x y:Int)(ha:0≤a):lap (gp a) x y≤1:=by
 by_cases hy:y=0
 · subst y;rw[gp_lap,z_zero];exact lap_axis_upper _ _ ha
 · exact (gp_lap_off a x y ha hy).2
theorem gp_deep_off (a:K)(x y:Int)(ha:0≤a)(ha1:a≤1)(hy:y≠0)(hs:1≤a*z x-mag (z y)):
 lap (gp a) x y=1:=by
 rw[gp_lap]
 by_cases hp:0<y
 · have h:=z_ge_one (K:=K) y hp
   rw[mag_pos _ (by grind)] at hs
   exact lap_off_deep _ _ _ ha ha1 h hs
 · have h:=z_ge_one (K:=K) (-y) (by omega)
   rw[←lap_even a (z x) (z y),←z_neg]
   rw[←mag_even (z (K:=K) y),←z_neg,mag_pos _ (by grind)] at hs
   exact lap_off_deep _ _ _ ha ha1 h hs
theorem gp_axis_deep (a:K)(x:Int)(ha:0≤a)(hx:0<x)(hs:1≤a*z x):
 lap (gp a) x 0=1-c a*z x:=by
 rw[gp_lap,z_zero];exact lap_axis_deep a (z x) ha (z_ge_one x hx) hs
theorem gp_axis_shallow (a:K)(x:Int)(ha:0≤a)(hx:0<x)(hs:a*z x≤1):
 lap (gp a) x 0=2*a*a*(1-z x*z x)*(den a)⁻¹:=by
 rw[gp_lap,z_zero];exact lap_axis_shallow a (z x) ha (z_ge_one x hx) hs
theorem c_one:c (1:K)=1:=by
 have he:den (1:K)=4:=by unfold den;grind
 unfold c;rw[he]
 have h:=Field.mul_inv_cancel (show (4:K)≠0 by grind)
 grind
theorem ray_stable (k:K)(hk:k≤1):stable (ray k):=by
 refine ⟨gp 1,fun x y=>phi_nonneg _ _ _,?_⟩
 intro x y
 unfold ray
 split
 next hh =>
   obtain ⟨hx,hy⟩:=hh;subst y
   have h:=z_ge_one (K:=K) x hx
   have hs:1≤(1:K)*z x:=by grind
   rw[gp_axis_deep 1 x (by grind) hx hs,c_one]
   have hm:=OrderedRing.mul_le_mul_of_nonneg_right hk (z_nonneg (K:=K) x (by omega))
   grind
 next hh =>
   have h:=gp_lap_upper (1:K) x y (by grind)
   grind
#print axioms z_add
#print axioms z_sub
#print axioms z_neg
#print axioms z_zero
#print axioms z_one
#print axioms z_le
#print axioms z_pos
#print axioms z_nonneg
#print axioms z_nonpos
#print axioms z_ge_one
#print axioms z_shift
#print axioms z_unshift
#print axioms gp_lap
#print axioms gp_lap_off
#print axioms gp_lap_upper
#print axioms gp_deep_off
#print axioms gp_axis_deep
#print axioms gp_axis_shallow
#print axioms c_one
#print axioms ray_stable
end SandpileGrid
