import SandpileMass
namespace SandpileOccupation
open Lean.Grind SandpileField SandpileGrid SandpileWalk SandpileMass
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
def L (f:Nat→K)(i:Nat):K:=(if i=0 then 0 else f (i-1))+f (i+1)
def mass (t:Nat)(f:Nat→K):K:=sumN (t+1) (fun i=>killed t i*f i)
theorem mass_zero (f:Nat→K):mass 0 f=f 0:=by
 unfold mass
 rw[sum_succ,sum_zero,kill_zero,if_pos rfl]
 grind
theorem mass_add (t:Nat)(f g:Nat→K):mass t (fun i=>f i+g i)=mass t f+mass t g:=by
 unfold mass
 have he:=sum_congr (t+1) (fun i=>killed t i*(f i+g i)) (fun i=>killed t i*f i+killed t i*g i) (by intro i hi;grind)
 rw[he,sum_add]
theorem mass_scale (t:Nat)(a:K)(f:Nat→K):mass t (fun i=>a*f i)=a*mass t f:=by
 unfold mass
 have he:=sum_congr (t+1) (fun i=>killed t i*(a*f i)) (fun i=>a*(killed t i*f i)) (by intro i hi;grind)
 rw[he,sum_scale]
theorem mass_nonneg (t:Nat)(f:Nat→K)(h:∀i,0≤f i):0≤mass t f:=by
 unfold mass
 exact sum_nonneg _ _ (fun i _=>OrderedRing.mul_nonneg (kill_nonneg t i) (h i))
theorem mass_le (t:Nat)(f g:Nat→K)(h:∀i,f i≤g i):mass t f≤mass t g:=by
 unfold mass
 exact sum_le _ _ _ (fun i _=>OrderedRing.mul_le_mul_of_nonneg_left (h i) (kill_nonneg t i))
theorem mass_step (t:Nat)(f:Nat→K):mass (t+1) f=mass t (L f):=by
 unfold mass
 rw[sum_head (t+1),kill_step0]
 have he:=sum_congr (t+1) (fun i=>killed (t+1) (i+1)*f (i+1))
   (fun i=> killed t i*f (i+1)+killed t (i+2)*f (i+1)) (by intro i hi;rw[kill_step];grind)
 rw[he,sum_add]
 have hL:=sum_congr (t+1) (fun i=>killed t i*L f i)
   (fun i=>killed t i*(if i=0 then 0 else f (i-1))+killed t i*f (i+1)) (by intro i hi;unfold L;grind)
 rw[hL,sum_add]
 have h1:sumN (t+1) (fun i=>killed t (i+2)*f (i+1))=sumN t (fun i=>killed t (i+2)*f (i+1)):=by
   rw[sum_succ,kill_support t (t+2) (by omega)];grind
 have h2:sumN (t+1) (fun i=>killed t i*(if i=0 then 0 else f (i-1)))=
   sumN t (fun i=>killed t (i+1)*f i):=by
   rw[sum_head,if_pos rfl]
   have he:=sum_congr t (fun i=>killed t (i+1)*(if i+1=0 then 0 else f (i+1-1))) (fun i=>killed t (i+1)*f i) (by intro i hi;rw[if_neg (by omega),show i+1-1=i by omega])
   rw[he];grind
 have h3:sumN (t+1) (fun i=>killed t (i+1)*f i)=sumN t (fun i=>killed t (i+1)*f i):=by
   rw[sum_succ,kill_support t (t+1) (by omega)];grind
 have h4:sumN (t+1) (fun i=>killed t (i+1)*f i)=killed t 1*f 0+sumN t (fun i=>killed t (i+2)*f (i+1)):=by
   rw[sum_head]
 grind
def L2 (f:Nat→Nat→K)(i j:Nat):K:=L (fun i'=>L (f i') j) i
def mass2 (t:Nat)(f:Nat→Nat→K):K:=mass t (fun i=>mass t (f i))
def p4 : Nat→K
| 0=>1
| t+1=>p4 t*4⁻¹
theorem p4_zero:p4 (K:=K) 0=1:=rfl
theorem p4_step (t:Nat):p4 (K:=K) (t+1)=p4 t*4⁻¹:=rfl
theorem p4_pos (t:Nat):0<p4 (K:=K) t:=by
 induction t with
 | zero=>rw[p4_zero];grind
 | succ t ih=>rw[p4_step];exact OrderedRing.mul_pos ih (inv_pos _ (by grind))
theorem p4_even (t:Nat):p4 (K:=K) (2*t)=p4 t*p4 t:=by
 induction t with
 | zero=>rw[show 2*0=0 by omega,p4_zero];grind
 | succ t ih=>rw[show 2*(t+1)=2*t+1+1 by omega,p4_step,p4_step,ih,p4_step];grind
def prob2 (t:Nat)(f:Nat→Nat→K):K:=p4 t*mass2 t f
theorem mass_L (t:Nat)(f:Nat→Nat→K)(i:Nat):
 mass t (fun j=>L (fun i'=>f i' j) i)=L (fun i'=>mass t (f i')) i:=by
 unfold L
 by_cases hi:i=0
 · subst i
   change mass t (fun j=>(0:K)+f 1 j)=0+mass t (f 1)
   have he:=mass_add t (fun _=>(0:K)) (f 1)
   have h0:mass t (fun _=>(0:K))=0:=by
     unfold mass
     have he:=sum_congr (t+1) (fun i=>killed t i*(0:K)) (fun _=>(0:K)) (by intro i hi;grind)
     rw[he,sum_const]
     grind
   rw[he,h0]
 · simp only[if_neg hi];exact mass_add t (f (i-1)) (f (i+1))
theorem mass2_step (t:Nat)(f:Nat→Nat→K):mass2 (t+1) f=mass2 t (L2 f):=by
 unfold mass2
 rw[mass_step]
 simp only[mass_step]
 congr 1
 funext i
 exact (mass_L t (fun i' j=>L (f i') j) i).symm
theorem prob2_zero (f:Nat→Nat→K):prob2 0 f=f 0 0:=by
 unfold prob2 mass2
 rw[p4_zero,mass_zero,mass_zero];grind
theorem prob2_step (t:Nat)(f:Nat→Nat→K):prob2 (t+1) f=4⁻¹*prob2 t (L2 f):=by
 unfold prob2
 rw[p4_step,mass2_step];grind
theorem prob2_add (t:Nat)(f g:Nat→Nat→K):prob2 t (fun i j=>f i j+g i j)=prob2 t f+prob2 t g:=by
 unfold prob2 mass2
 simp only[mass_add];grind
theorem prob2_scale (t:Nat)(a:K)(f:Nat→Nat→K):prob2 t (fun i j=>a*f i j)=a*prob2 t f:=by
 unfold prob2 mass2
 simp only[mass_scale];grind
theorem prob2_nonneg (t:Nat)(f:Nat→Nat→K)(h:∀i j,0≤f i j):0≤prob2 t f:=by
 unfold prob2 mass2
 exact OrderedRing.mul_nonneg (by have hp:=p4_pos (K:=K) t;grind) (mass_nonneg _ _ (fun i=>mass_nonneg _ _ (h i)))
theorem prob2_le (t:Nat)(f g:Nat→Nat→K)(h:∀i j,f i j≤g i j):prob2 t f≤prob2 t g:=by
 unfold prob2 mass2
 exact OrderedRing.mul_le_mul_of_nonneg_left (mass_le _ _ _ (fun i=>mass_le _ _ _ (h i))) (by have hp:=p4_pos (K:=K) t;grind)
theorem potential_sum (u r:Nat→Nat→K)(hu:∀i j,0≤u i j)
 (hr:∀i j,r i j+L2 u i j≤4*u i j)(T:Nat):
 sumN T (fun t=>prob2 t r)≤4*u 0 0:=by
 have hStep(t:Nat):prob2 t r+4*prob2 (t+1) u≤4*prob2 t u:=by
   have h:=prob2_le t _ _ hr
   rw[prob2_add,prob2_scale] at h
   rw[prob2_step]
   have hi:=Field.mul_inv_cancel (show (4:K)≠0 by grind)
   grind
 have hTel:sumN T (fun t=>prob2 t r)+4*prob2 T u≤4*u 0 0:=by
   induction T with
   | zero=>rw[sum_zero,prob2_zero];grind
   | succ T ih=>rw[sum_succ];have h:=hStep T;grind
 have h:=prob2_nonneg T u hu
 grind
#print axioms mass_zero
#print axioms mass_add
#print axioms mass_scale
#print axioms mass_nonneg
#print axioms mass_le
#print axioms mass_step
#print axioms p4_zero
#print axioms p4_step
#print axioms p4_pos
#print axioms p4_even
#print axioms mass_L
#print axioms mass2_step
#print axioms prob2_zero
#print axioms prob2_step
#print axioms prob2_add
#print axioms prob2_scale
#print axioms prob2_nonneg
#print axioms prob2_le
#print axioms potential_sum
end SandpileOccupation

