import Std
set_option linter.unusedSectionVars false
namespace SandpileField
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
def pp (d:K):K := if 0≤d then d else 0
def mag (d:K):K := if 0≤d then d else -d
theorem pp_nonneg (d:K):0≤pp d:=by unfold pp;split <;> grind
theorem pp_mono (x y:K)(h:x≤y):pp x≤pp y:=by unfold pp;split <;> split <;> grind
theorem pp_pos (x:K)(h:0≤x):pp x=x:=by simp[pp,h]
theorem pp_neg (x:K)(h:x≤0):pp x=0:=by unfold pp;split <;> grind
theorem mag_nonneg (x:K):0≤mag x:=by unfold mag;split <;> grind
theorem mag_even (x:K):mag (-x)=mag x:=by unfold mag;split <;> split <;> grind
theorem mag_pos (x:K)(h:0≤x):mag x=x:=by simp[mag,h]
theorem mag_lip (x:K): mag x-1≤mag (x+1) ∧ mag x-1≤mag (x-1):=by
 unfold mag; split <;> split <;> split <;> grind
theorem square_mono (x y:K)(hx:0≤x)(hxy:x≤y):x*x≤y*y:=by
 have h:=OrderedRing.mul_le_mul_of_nonneg_right hxy hx
 have h' := OrderedRing.mul_le_mul_of_nonneg_left hxy (show 0≤y by grind)
 grind
theorem sq_nonneg (x:K):0≤x*x:=by
 by_cases h:0≤x
 · exact OrderedRing.mul_nonneg h h
 · have hn:0≤ -x:=by grind
   have hh:=OrderedRing.mul_nonneg hn hn
   grind
theorem sec_bounds (d h:K)(hh:0≤h):
 0≤pp (d+h)*pp (d+h)+pp (d-h)*pp (d-h)-2*pp d*pp d ∧
 pp (d+h)*pp (d+h)+pp (d-h)*pp (d-h)-2*pp d*pp d≤2*h*h:=by
 by_cases hd:h≤d
 · rw[pp_pos (d+h) (by grind),pp_pos (d-h) (by grind),pp_pos d (by grind)]
   have hs:=sq_nonneg h;grind
 by_cases hn:d≤ -h
 · rw[pp_neg (d+h) (by grind),pp_neg (d-h) (by grind),pp_neg d (by grind)]
   have hs:=sq_nonneg h;grind
 rw[pp_pos (d+h) (by grind),pp_neg (d-h) (by grind)]
 by_cases h0:0≤d
 · rw[pp_pos d h0]
   have h1:=sq_nonneg (d-h)
   have h2:=OrderedRing.mul_nonneg h0 (show 0≤h-d by grind)
   have h3:=OrderedRing.mul_nonneg h0 h0
   have h4:=sq_nonneg h
   grind
 · rw[pp_neg d (by grind)]
   have hs:=square_mono (d+h) h (by grind) (by grind)
   have h1:=sq_nonneg (d+h)
   have h2:=sq_nonneg h
   grind
theorem inv_pos (d:K)(hd:0<d):0<d⁻¹:=by
 have hn:d≠0:=by grind
 have h:=Field.mul_inv_cancel hn
 by_cases hi:0<d⁻¹
 · exact hi
 · have hi':d⁻¹≤0:=by grind
   have h0:=OrderedRing.mul_le_mul_of_nonneg_left hi' (show 0≤d by grind)
   grind
def den (a:K):K:=2*(1+a*a)
theorem den_pos (a:K):0<den a:=by
 have h:=sq_nonneg a
 unfold den
 grind
def phi (a x y:K):K:=pp (a*x-mag y)*pp (a*x-mag y)*(den a)⁻¹
def lapR (u:K→K→K)(x y:K):K:=u (x+1) y+u (x-1) y+u x (y+1)+u x (y-1)-4*u x y
def c (a:K):K:=4*a*(den a)⁻¹
theorem phi_nonneg (a x y:K):0≤phi a x y:=by
 unfold phi
 exact OrderedRing.mul_nonneg (sq_nonneg _) (show 0≤(den a)⁻¹ by have h:=inv_pos _ (den_pos a);grind)
theorem phi_even (a x y:K):phi a x (-y)=phi a x y:=by unfold phi;rw[mag_even]
theorem lap_even (a x y:K):lapR (phi a) x (-y)=lapR (phi a) x y:=by
 unfold lapR
 rw[phi_even,phi_even,phi_even]
 rw[show -y+1= -(y-1) by grind,show -y-1= -(y+1) by grind,phi_even,phi_even]
 grind
theorem lap_off_pos (a x y:K)(hy:1≤y):
 lapR (phi a) x y =
 (pp (a*x-y+a)*pp (a*x-y+a)+pp (a*x-y-a)*pp (a*x-y-a)+
 pp (a*x-y-1)*pp (a*x-y-1)+pp (a*x-y+1)*pp (a*x-y+1)-4*pp (a*x-y)*pp (a*x-y))*(den a)⁻¹:=by
 unfold lapR phi
 rw[mag_pos y (by grind),mag_pos (y+1) (by grind),mag_pos (y-1) (by grind)]
 rw[show a*(x+1)-y=a*x-y+a by grind,show a*(x-1)-y=a*x-y-a by grind,
    show a*x-(y+1)=a*x-y-1 by grind,show a*x-(y-1)=a*x-y+1 by grind]
 grind
theorem lap_off_bounds (a x y:K)(ha:0≤a)(hy:1≤y):
 0≤lapR (phi a) x y ∧ lapR (phi a) x y≤1:=by
 rw[lap_off_pos a x y hy]
 have h1:=sec_bounds (a*x-y) a ha
 have h2:=sec_bounds (a*x-y) 1 (by grind)
 have hd:=inv_pos (den a) (den_pos a)
 have hinv:=Field.mul_inv_cancel (show den a≠0 by have h:=den_pos a;grind)
 let N:=pp (a*x-y+a)*pp (a*x-y+a)+pp (a*x-y-a)*pp (a*x-y-a)+pp (a*x-y-1)*pp (a*x-y-1)+pp (a*x-y+1)*pp (a*x-y+1)-4*pp (a*x-y)*pp (a*x-y)
 have hN:0≤N:=by dsimp[N];grind
 have hN2:N≤den a:=by dsimp[N,den];grind
 exact ⟨OrderedRing.mul_nonneg hN (by grind),by have h:=OrderedRing.mul_le_mul_of_nonneg_right hN2 (show 0≤(den a)⁻¹ by grind);grind⟩
theorem lap_off_deep (a x y:K)(ha:0≤a)(ha1:a≤1)(hy:1≤y)(hs:1≤a*x-y):
 lapR (phi a) x y=1:=by
 rw[lap_off_pos a x y hy]
 rw[pp_pos _ (by grind),pp_pos _ (by grind),pp_pos _ (by grind),pp_pos _ (by grind),pp_pos _ (by grind)]
 have hi:=Field.mul_inv_cancel (show den a≠0 by have h:=den_pos a;grind)
 have he: (a*x-y+a)*(a*x-y+a)+(a*x-y-a)*(a*x-y-a)+(a*x-y-1)*(a*x-y-1)+(a*x-y+1)*(a*x-y+1)-4*(a*x-y)*(a*x-y)=den a:=by unfold den;grind
 rw[he];exact hi
theorem lap_axis (a x:K):
 lapR (phi a) x 0 =
 (pp (a*x+a)*pp (a*x+a)+pp (a*x-a)*pp (a*x-a)+
 2*pp (a*x-1)*pp (a*x-1)-4*pp (a*x)*pp (a*x))*(den a)⁻¹:=by
 unfold lapR phi
 have m0:mag (0:K)=0:=mag_pos _ (by grind)
 have m1:mag (1:K)=1:=mag_pos _ (by grind)
 have mm:mag (0-1:K)=1:=by rw[show (0-1:K)= -1 by grind,mag_even,m1]
 have mp:mag (0+1:K)=1:=by rw[show (0+1:K)=1 by grind,m1]
 rw[m0,mm,mp]
 rw[show a*(x+1)-0=a*x+a by grind,show a*(x-1)-0=a*x-a by grind,show a*x-0=a*x by grind]
 grind
theorem lap_axis_upper (a x:K)(ha:0≤a):lapR (phi a) x 0≤1:=by
 rw[lap_axis]
 have h1:=sec_bounds (a*x) a ha
 have h2:=square_mono (pp (a*x-1)) (pp (a*x)) (pp_nonneg _) (pp_mono _ _ (by grind))
 have hd:=inv_pos (den a) (den_pos a)
 have hi:=Field.mul_inv_cancel (show den a≠0 by have h:=den_pos a;grind)
 let N:=pp (a*x+a)*pp (a*x+a)+pp (a*x-a)*pp (a*x-a)+2*pp (a*x-1)*pp (a*x-1)-4*pp (a*x)*pp (a*x)
 have hN:N≤den a:=by dsimp[N,den];have h:=sq_nonneg (1:K);grind
 have h:=OrderedRing.mul_le_mul_of_nonneg_right hN (show 0≤(den a)⁻¹ by grind)
 grind
theorem lap_axis_deep (a x:K)(ha:0≤a)(hx:1≤x)(hs:1≤a*x):
 lapR (phi a) x 0=1-c a*x:=by
 rw[lap_axis]
 have h0:=OrderedRing.mul_nonneg ha (show 0≤x-1 by grind)
 have h1:=OrderedRing.mul_nonneg ha (show 0≤x+1 by grind)
 rw[pp_pos _ (by grind),pp_pos _ (by grind),pp_pos _ (by grind),pp_pos _ (by grind)]
 have hi:=Field.mul_inv_cancel (show den a≠0 by have h:=den_pos a;grind)
 have he:(a*x+a)*(a*x+a)+(a*x-a)*(a*x-a)+2*(a*x-1)*(a*x-1)-4*(a*x)*(a*x)=den a-4*a*x:=by unfold den;grind
 rw[he]
 unfold c
 grind
theorem lap_axis_shallow (a x:K)(ha:0≤a)(hx:1≤x)(hs:a*x≤1):
 lapR (phi a) x 0=2*a*a*(1-x*x)*(den a)⁻¹:=by
 rw[lap_axis]
 have h0:=OrderedRing.mul_nonneg ha (show 0≤x-1 by grind)
 have h1:=OrderedRing.mul_nonneg ha (show 0≤x+1 by grind)
 have h2:=OrderedRing.mul_nonneg ha (show 0≤x by grind)
 rw[pp_pos _ (by grind),pp_pos _ (by grind),pp_neg _ (by grind),pp_pos _ h2]
 grind
theorem phi_nonpos (a x y:K)(ha:0≤a)(hx:x≤0):phi a x y=0:=by
 have h:=OrderedRing.mul_le_mul_of_nonneg_left hx ha
 have hm:=mag_nonneg y
 unfold phi
 rw[pp_neg _ (by grind)]
 grind
theorem lap_nonpos (a x y:K)(ha:0≤a)(hx:x≤0):0≤lapR (phi a) x y:=by
 unfold lapR
 rw[phi_nonpos a x y ha hx]
 have h1:=phi_nonneg a (x+1) y
 have h2:=phi_nonneg a (x-1) y
 have h3:=phi_nonneg a x (y+1)
 have h4:=phi_nonneg a x (y-1)
 grind
#print axioms pp_nonneg
#print axioms pp_mono
#print axioms pp_pos
#print axioms pp_neg
#print axioms mag_nonneg
#print axioms mag_even
#print axioms mag_pos
#print axioms mag_lip
#print axioms square_mono
#print axioms sq_nonneg
#print axioms sec_bounds
#print axioms inv_pos
#print axioms den_pos
#print axioms phi_nonneg
#print axioms phi_even
#print axioms lap_even
#print axioms lap_off_pos
#print axioms lap_off_bounds
#print axioms lap_off_deep
#print axioms lap_axis
#print axioms lap_axis_upper
#print axioms lap_axis_deep
#print axioms lap_axis_shallow
#print axioms phi_nonpos
#print axioms lap_nonpos
end SandpileField
