import Std
namespace MemoryBoundsStd
open Lean.Grind
section Collar
variable {A:Type} [Mul A] [One A]
def power (a:A):Nat→A
 | 0=>1
 | n+1=>power a n*a
theorem power_left (assoc:∀a b c:A,(a*b)*c=a*(b*c))
 (oneLeft:∀a:A,1*a=a) (oneRight:∀a:A,a*1=a)(a:A)(n:Nat):
 a*power a n=power a n*a:=by
 induction n with
 | zero => simp only [power,oneLeft,oneRight]
 | succ n ih => simp only [power]; rw[←assoc,ih,assoc]
theorem confined_paths (assoc:∀a b c:A,(a*b)*c=a*(b*c))
 (oneRight:∀a:A,a*1=a)(K C:A)(R:Nat→A)(m:Nat)
 (inside:∀j≤m,R j*C=R j)
 (step:∀j<m,(R j*K)*R (j+1)=R j*K):
 R 0*power K m=R 0*power ((C*K)*C) m:=by
 have hR:∀j≤m,0<j→(R 0*power K j)*R j=R 0*power K j:=by
   intro j
   induction j with
   | zero => omega
   | succ j ih =>
     intro hj _
     rw[power,←assoc]
     by_cases hz:j=0
     · subst j;rw[power,oneRight];exact step 0 (by omega)
     · have h:=ih (by omega) (by omega)
       calc
         _=(((R 0*power K j)*R j)*K)*R (j+1):=by rw[h]
         _=(R 0*power K j)*((R j*K)*R (j+1)):=by simp only [assoc]
         _=(R 0*power K j)*(R j*K):=by rw[step j (by omega)]
         _=(R 0*power K j)*K:=by rw[←assoc,h]
 have hC:∀j≤m,(R 0*power K j)*C=R 0*power K j:=by
   intro j hj
   by_cases hz:j=0
   · subst j;rw[power,oneRight];exact inside 0 (by omega)
   · have h:=hR j hj (by omega)
     calc
       _=((R 0*power K j)*R j)*C:=by rw[h]
       _=(R 0*power K j)*(R j*C):=assoc _ _ _
       _=R 0*power K j:=by rw[inside j hj,h]
 have hP:∀j≤m,R 0*power K j=R 0*power ((C*K)*C) j:=by
   intro j
   induction j with
   | zero => intro _;simp only [power]
   | succ j ih =>
     intro hj
     symm
     calc
       R 0*power ((C*K)*C) (j+1)=(R 0*power ((C*K)*C) j)*((C*K)*C):=by simp only [power,assoc]
       _=(R 0*power K j)*((C*K)*C):=by rw[←ih (by omega)]
       _=(((R 0*power K j)*C)*K)*C:=by simp only [assoc]
       _=((R 0*power K j)*K)*C:=by rw[hC j (by omega)]
       _=(R 0*power K (j+1))*C:=by simp only [power,assoc]
       _=R 0*power K (j+1):=hC (j+1) hj
 exact hP m (by omega)

variable {Kf:Type} [Field Kf] [LE Kf] [LT Kf] [Std.IsLinearOrder Kf] [Std.LawfulOrderLT Kf] [OrderedRing Kf]
theorem scalar_power_nonneg (a:Kf)(ha:0≤a)(n:Nat):0≤power a n:=by
 induction n with
 | zero => simp [power];grind
 | succ n ih => rw[power];exact OrderedRing.mul_nonneg ih ha
theorem scalar_power_mul (a b:Kf)(n:Nat):power a n*power b n=power (a*b) n:=by
 induction n with
 | zero => simp [power];grind
 | succ n ih => simp only [power];grind
theorem norm_power (norm:A→Kf)(hN:∀a,0≤norm a)
 (h1:norm 1≤1)(hM:∀a b,norm (a*b)≤norm a*norm b)
 (a:A)(c:Kf)(hc:norm a≤c)(n:Nat):norm (power a n)≤power c n:=by
 have hc0:0≤c:=by have:=hN a;grind
 induction n with
 | zero => simpa [power] using h1
 | succ n ih =>
   rw[power,power]
   have h:=hM (power a n) a
   have hp:=OrderedRing.mul_le_mul_of_nonneg_right ih (hN a)
   have hq:=OrderedRing.mul_le_mul_of_nonneg_left hc (scalar_power_nonneg c hc0 n)
   exact Std.le_trans h (Std.le_trans hp hq)
theorem inverse_power (assoc:∀a b c:A,(a*b)*c=a*(b*c))
 (oneLeft:∀a:A,1*a=a)(oneRight:∀a:A,a*1=a)
 (K F L:A)(hinv:(K*F)*L=F)(n:Nat):
 (power K n*F)*power L n=F:=by
 induction n with
 | zero => simp only [power,oneLeft,oneRight]
 | succ n ih =>
   have hL:=power_left assoc oneLeft oneRight L n
   calc
    _=((power K n*K)*F)*(L*power L n):=by rw[power,power,←hL]
    _=(power K n*((K*F)*L))*power L n:=by simp only [assoc]
    _=(power K n*F)*power L n:=by rw[hinv]
    _=F:=ih

theorem barrier (assoc:∀a b c:A,(a*b)*c=a*(b*c))
 (oneLeft:∀a:A,1*a=a)(oneRight:∀a:A,a*1=a)
 (norm:A→Kf)(hN:∀a,0≤norm a)(h1:norm 1≤1)
 (hM:∀a b,norm (a*b)≤norm a*norm b)
 (K C F L:A)(R:Nat→A)(m:Nat)(a b:Kf)
 (inside:∀j≤m,R j*C=R j)
 (step:∀j<m,(R j*K)*R (j+1)=R j*K)
 (hR:norm (R 0)≤1)(hF:norm F≤1)(hinv:(K*F)*L=F)
 (hK:norm ((C*K)*C)≤a)(hL:norm L≤b):
 norm (R 0*F)≤power (a*b) m:=by
 have hP:=confined_paths assoc oneRight K C R m inside step
 have hI:=inverse_power assoc oneLeft oneRight K F L hinv m
 have eq:R 0*F=(R 0*power ((C*K)*C) m)*(F*power L m):=by
   rw[←hP]
   calc
     _=R 0*((power K m*F)*power L m):=by rw[hI]
     _=(R 0*power K m)*(F*power L m):=by simp only [assoc]
 have hpa:=norm_power norm hN h1 hM ((C*K)*C) a hK m
 have hpb:=norm_power norm hN h1 hM L b hL m
 have ha0:0≤a:=by have:=hN ((C*K)*C);grind
 have hb0:0≤b:=by have:=hN L;grind
 have hA:=hM (R 0) (power ((C*K)*C) m)
 have hB:=hM F (power L m)
 have ha:=OrderedRing.mul_le_mul_of_nonneg_right hR (hN (power ((C*K)*C) m))
 have hb:=OrderedRing.mul_le_mul_of_nonneg_right hF (hN (power L m))
 have hAA:norm (R 0*power ((C*K)*C) m)≤power a m:=by grind
 have hBB:norm (F*power L m)≤power b m:=by grind
 have hAB:=hM (R 0*power ((C*K)*C) m) (F*power L m)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hAA (hN (F*power L m))
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left hBB (scalar_power_nonneg a ha0 m)
 rw[eq,←scalar_power_mul]
 exact Std.le_trans hAB (Std.le_trans h2 h3)
end Collar

section Reservoir
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def sum (n:Nat)(f:Nat→K):K:=
 match n with
 | 0=>0
 | k+1=>sum k f+f k
theorem sum_mono (n:Nat)(f g:Nat→K)(h:∀i<n,f i≤g i):sum n f≤sum n g:=by
 induction n with
 | zero => simp [sum]
 | succ n ih =>
   have h0:=ih (fun i hi=>h i (by omega))
   have h1:=h n (by omega)
   simp only [sum]
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_add (n:Nat)(f g:Nat→K):sum n (fun i=>f i+g i)=sum n f+sum n g:=by
 induction n with
 | zero => unfold sum;grind
 | succ n ih => simp only [sum];rw[ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_scale (n:Nat)(a:K)(f:Nat→K):sum n (fun i=>a*f i)=a*sum n f:=by
 induction n with
 | zero => unfold sum;grind
 | succ n ih => simp only [sum];rw[ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_zero (n:Nat):sum n (fun _=> (0:K))=0:=by
 induction n with
 | zero => rfl
 | succ n ih => simp only [sum];rw[ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_swap (n m:Nat)(f:Nat→Nat→K):
 sum n (fun i=>sum m (fun j=>f i j))=sum m (fun j=>sum n (fun i=>f i j)):=by
 induction n with
 | zero =>
   rw[sum]
   change (0:K)=sum m (fun _=>0)
   rw[sum_zero]
 | succ n ih =>
   rw[sum,ih]
   have h:(fun j=>sum (n+1) (fun i=>f i j))=(fun j=>sum n (fun i=>f i j)+f n j):=by
     funext j;rw[sum]
   rw[h,sum_add]
theorem cold_tail (n:Nat)(E:Nat→K)(P:Nat→Nat→K)(exp:K→K)
 (exp_pos:∀x,0<exp x)(exp_mono:∀x y,x≤y→exp x≤exp y)
 (exp_add:∀x y,exp (x+y)=exp x*exp y)
 (β L D:K)(hβ:0≤β)(hp:∀i<n,∀j<n,0≤P i j)
 (hc:∀j<n,sum n (fun i=>P i j)≤D):
 sum n (fun i=>sum n (fun j=>@ite K (E j+L≤E i) (Classical.propDecidable _) (exp (-β*E i)*P i j) 0))
 ≤ (exp (-β*L)*D)*sum n (fun j=>exp (-β*E j)):=by
 classical
 rw[sum_swap,←sum_scale]
 apply sum_mono
 intro j hj
 have hx:0<exp (-β*L)*exp (-β*E j):=OrderedRing.mul_pos (exp_pos _) (exp_pos _)
 have hA:sum n (fun i=>@ite K (E j+L≤E i) (Classical.propDecidable _) (exp (-β*E i)*P i j) 0)
       ≤sum n (fun i=>(exp (-β*L)*exp (-β*E j))*P i j):=by
   apply sum_mono
   intro i hi
   split
   · rename_i h
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left h hβ
     have h2: -β*E i≤(-β*L)+(-β*E j):=by grind
     have h3:=exp_mono _ _ h2
     rw[exp_add] at h3
     exact OrderedRing.mul_le_mul_of_nonneg_right h3 (hp i hi j hj)
   · exact OrderedRing.mul_nonneg (by grind) (hp i hi j hj)
 rw[sum_scale] at hA
 have hB:=OrderedRing.mul_le_mul_of_nonneg_left (hc j hj) (show 0≤exp (-β*L)*exp (-β*E j) by grind)
 exact Std.le_trans hA (by grind)
end Reservoir
end MemoryBoundsStd
#print axioms MemoryBoundsStd.confined_paths
#print axioms MemoryBoundsStd.barrier
#print axioms MemoryBoundsStd.cold_tail


