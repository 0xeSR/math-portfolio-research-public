import Std
namespace LinearTraps
open Lean.Grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable local instance (p:Prop) : Decidable p := Classical.propDecidable p
local instance : NatCast K := Semiring.natCast
def sq (x:K):K:=x*x
def sumN : Nat→(Nat→K)→K
 | 0,_=>0
 | n+1,f=>sumN n f+f n
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_add (n:Nat)(f g:Nat→K):sumN n (fun i=>f i+g i)=sumN n f+sumN n g:=by
 induction n with
 | zero=>simp[sumN];grind
 | succ n ih=>simp only[sumN,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_scale (n:Nat)(f:Nat→K)(a:K):sumN n (fun i=>a*f i)=a*sumN n f:=by
 induction n with
 | zero=>simp[sumN];grind
 | succ n ih=>simp only[sumN,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_congr (n:Nat)(f g:Nat→K)(h:∀i,i<n→f i=g i):sumN n f=sumN n g:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only[sumN];rw[ih (fun i hi=>h i (by omega)),h n (by omega)]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_single (n j:Nat)(f:Nat→K)(h:j<n):
 sumN n (fun i=>if i=j then f i else 0)=f j:=by
 induction n with
 | zero=>omega
 | succ n ih=>
   by_cases hj:j=n
   · subst j
     have hz:sumN n (fun i=>if i=n then f i else 0)=0:=by
       have hh:=sum_congr n (fun i=>if i=n then f i else 0) (fun _=>0) (fun i hi=>by simp[show i≠n by omega])
       have h0:∀m:Nat,sumN m (fun _=>(0:K))=0:=by intro m;induction m <;> simp_all[sumN] <;> grind
       exact hh.trans (h0 n)
     simp[sumN,hz];grind
   · have hlt:j<n:=by omega
     simp[sumN,ih hlt,Ne.symm hj];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_const (n:Nat)(a:K):sumN n (fun _=>a)=(n:K)*a:=by
 induction n with
 | zero=>simp[sumN,Semiring.natCast_zero];grind
 | succ n ih=>simp only[sumN,ih,Semiring.natCast_succ];grind
def trace (n:Nat)(A:Nat→Nat→K):K:=sumN n (fun i=>A i i)
def rad (n:Nat)(A:Nat→Nat→K)(e:Nat→K):K:=sumN n (fun i=>sumN n (fun j=>A i j*e i*e j))
def contract (n:Nat)(A H:Nat→Nat→K):K:=sumN n (fun i=>sumN n (fun j=>A i j*H i j))
def proj (e:Nat→K)(u v:K)(i j:Nat):K:=if i=j then u+v*e i*e j else v*e i*e j
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem contraction (n:Nat)(A:Nat→Nat→K)(e:Nat→K)(u v:K):
 contract n A (proj e u v)=u*trace n A+v*rad n A e:=by
 unfold contract trace rad
 have hrow:∀i,i<n→sumN n (fun j=>A i j*proj e u v i j)=u*A i i+v*sumN n (fun j=>A i j*e i*e j):=by
   intro i hi
   have he:∀j,j<n→A i j*proj e u v i j=(if j=i then u*A i j else 0)+v*(A i j*e i*e j):=by
     intro j _
     unfold proj
     by_cases hij:i=j
     · subst j;simp;grind
     · rw[if_neg hij,if_neg (Ne.symm hij)];grind
   rw[sum_congr _ _ _ he,sum_add,sum_single n i _ hi,sum_scale]
 rw[sum_congr _ _ _ hrow,sum_add,sum_scale,sum_scale]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem projection_trace (n:Nat)(e:Nat→K)(u v:K)(he:sumN n (fun i=>e i*e i)=1):
 trace n (proj e u v)=(n:K)*u+v:=by
 unfold trace
 have h:∀i,i<n→proj e u v i i=u+v*(e i*e i):=by intro i _;simp[proj];grind
 rw[sum_congr _ _ _ h,sum_add,sum_const,sum_scale,he]
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem projection_rad (n:Nat)(e:Nat→K)(u v:K)(he:sumN n (fun i=>e i*e i)=1):
 rad n (proj e u v) e=u+v:=by
 unfold rad
 have hrow:∀i,i<n→sumN n (fun j=>proj e u v i j*e i*e j)=u*(e i*e i)+v*(e i*e i):=by
   intro i hi
   have heq:∀j,j<n→proj e u v i j*e i*e j=(if j=i then u*(e i*e i) else 0)+(v*(e i*e i))*(e j*e j):=by
     intro j _
     unfold proj
     by_cases hij:i=j
     · subst j;simp;grind
     · rw[if_neg hij,if_neg (Ne.symm hij)];grind
   rw[sum_congr _ _ _ heq,sum_add,sum_single n i _ hi,sum_scale,he]
   grind
 rw[sum_congr _ _ _ hrow,sum_add,sum_scale,sum_scale,he]
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem radial_contraction (n:Nat)(e:Nat→K)(α β hprime y:K)(he:sumN n (fun i=>e i*e i)=1):
 contract n (proj e β (α-β)) (proj e y (hprime-y))=α*hprime+((n:K)-1)*β*y:=by
 rw[contraction,projection_trace _ _ _ _ he,projection_rad _ _ _ _ he]
 grind
theorem trap_interpolation (d a b t hp y:K)(hd:1≤d)(hb:0<b)(ht:0≤t)(ht1:t≤1)(hy:y≤1)(hh:hp≤y)
 (hode:t=0∨hp= -((d-1)*a)*y):
 (((1-t)*b+t)*hp+(d-1)*((1-t)*b+t*a)*y)/(d*b)≤1:=by
 have h1:hp+(d-1)*y≤d:=by
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left hy (show 0≤d-1 by grind);grind
 have ht0:0≤(1-t)*b:=OrderedRing.mul_nonneg (by grind) (by grind)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 ht0
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right (show 1-t≤1 by grind) (show 0≤d*b from OrderedRing.mul_nonneg (by grind) (by grind))
 have hz:t*(hp+(d-1)*a*y)=0:=by rcases hode with h|h <;> grind
 have hden:0<d*b:=OrderedRing.mul_pos (by grind) hb
 have hi:0≤(d*b)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hc:d*b*(d*b)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hu:((1-t)*b+t)*hp+(d-1)*((1-t)*b+t*a)*y≤d*b:=by grind
 have hfin:=OrderedRing.mul_le_mul_of_nonneg_right hu hi
 grind
#print axioms LinearTraps.radial_contraction
#print axioms LinearTraps.trap_interpolation

structure PowerData (K:Type) [Field K] [LE K] [LT K] where
 pow:K→K→K
 exp:K→K
 log:K→K
 powExp:∀r a,0<r→pow r a=exp (a*log r)
 expPos:∀x,0<exp x
 expZero:exp 0=1
 expAdd:∀x y,exp (x+y)=exp x*exp y
 expMono:∀x y,x≤y→exp x≤exp y
 expLog:∀x,0<x→exp (log x)=x
 logOne:log 1=0
 logBound:∀x,1≤x→log x≤x-1
 logBoundMid:∀x,1≤x→x≤2→x-1≤2*log x
 powDec:∀a x y,a≤0→0<x→x≤y→pow y a≤pow x a
def θ (q r:K):K:=2+q-(1+q)*r
noncomputable def shape (E:PowerData K)(q r:K):K:=
 if r≤1 then r else if r≤2 then E.exp ((2+q)*E.log r-(1+q)*(r-1))
 else E.exp ((1+q)*(2*E.log 2-1))*E.pow r (-q)
noncomputable def prime (E:PowerData K)(q r:K):K:=
 if r≤1 then 1 else if r≤2 then θ q r*shape E q r/r else -q*shape E q r/r
theorem div_pos (a b:K)(ha:0<a)(hb:0<b):0<a/b:=by
 have hi:0<b⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hb
 have h:=OrderedRing.mul_pos ha hi
 grind
theorem div_nonneg (a b:K)(ha:0≤a)(hb:0<b):0≤a/b:=by
 have hi:0≤b⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (show 0≤b by grind)
 have h:=OrderedRing.mul_nonneg ha hi
 grind
theorem shape_mid (E:PowerData K)(q r:K)(hq:0≤q)(hr:1≤r)(hr2:r≤2):
 0<E.exp ((2+q)*E.log r-(1+q)*(r-1))∧
 E.pow r (-q)≤E.exp ((2+q)*E.log r-(1+q)*(r-1))∧
 E.exp ((2+q)*E.log r-(1+q)*(r-1))≤r:=by
 have h:=E.logBound r hr
 have h2:=E.logBoundMid r hr hr2
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤1+q by grind)
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left h2 (show 0≤1+q by grind)
 have h5: -q*E.log r≤(2+q)*E.log r-(1+q)*(r-1):=by grind
 have h6:(2+q)*E.log r-(1+q)*(r-1)≤E.log r:=by grind
 refine ⟨E.expPos _,?_,?_⟩
 · rw[E.powExp _ _ (by grind)];exact E.expMono _ _ h5
 · have hh:=E.expMono _ _ h6
   rwa[E.expLog _ (by grind)] at hh
theorem shape_at_two (E:PowerData K)(q:K):
 E.exp ((1+q)*(2*E.log 2-1))*E.pow 2 (-q)=E.exp ((2+q)*E.log 2-(1+q)*(2-1)):=by
 rw[E.powExp _ _ (by grind),←E.expAdd]
 congr 1
 grind
theorem shape_bounds (E:PowerData K)(q r:K)(hq:0≤q)(hr:0<r):
 0<shape E q r∧shape E q r≤r∧(1≤r→E.pow r (-q)≤shape E q r):=by
 unfold shape
 by_cases h1:r≤1
 · rw[if_pos h1]
   refine ⟨hr,by grind,?_⟩
   intro hR
   have he:r=1:=by grind
   rw[he,E.powExp _ _ (by grind),E.logOne,show -q*0=0 by grind,E.expZero]
   grind
 · rw[if_neg h1]
   by_cases h2:r≤2
   · rw[if_pos h2]
     have h:=shape_mid E q r hq (by grind) h2
     exact ⟨h.1,h.2.2,fun _=>h.2.1⟩
   · rw[if_neg h2]
     let c:=E.exp ((1+q)*(2*E.log 2-1))
     have hc:0<c:=E.expPos _
     have hpr:0<E.pow r (-q):=by rw[E.powExp _ _ hr];exact E.expPos _
     have hP:=E.powDec (-q) 2 r (by grind) (by grind) (by grind)
     have hC:1≤c:=by
       have hh:=OrderedRing.mul_nonneg (show 0≤1+q by grind) (show 0≤2*E.log 2-1 by have:=E.logBoundMid 2 (by grind) (by grind);grind)
       have hm:=E.expMono 0 ((1+q)*(2*E.log 2-1)) hh
       rw[E.expZero] at hm
       exact hm
     have hH:=shape_mid E q 2 hq (by grind) (by grind)
     have h0:=shape_at_two E q
     have hM:=OrderedRing.mul_le_mul_of_nonneg_left hP (show 0≤c by grind)
     have hL:=OrderedRing.mul_le_mul_of_nonneg_right hC (show 0≤E.pow r (-q) by grind)
     change 0<c*E.pow r (-q)∧c*E.pow r (-q)≤r∧(1≤r→E.pow r (-q)≤c*E.pow r (-q))
     unfold c at hM
     rw[h0] at hM
     exact ⟨OrderedRing.mul_pos hc hpr,by grind,fun _=>by grind⟩
theorem prime_bounds (E:PowerData K)(q r:K)(hq:0≤q)(hr:0<r):
 prime E q r≤shape E q r/r∧shape E q r/r≤1∧(2≤r→prime E q r= -q*shape E q r/r):=by
 have hb:=shape_bounds E q r hq hr
 have hi:0<r⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hr
 have hc:r*r⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hdiv:=OrderedRing.mul_le_mul_of_nonneg_right hb.2.1 (show 0≤r⁻¹ by grind)
 have hM:shape E q r/r≤1:=by grind
 have hY:0<shape E q r/r:=div_pos _ _ hb.1 hr
 refine ⟨?_,hM,?_⟩
 · unfold prime
   split
   · have hS:shape E q r=r:=by unfold shape;split <;> grind
     rw[hS]
     grind
   · split
     · have h0:=OrderedRing.mul_nonneg (show 0≤1+q by grind) (show 0≤r-1 by grind)
       have ht:θ q r≤1:=by unfold θ;grind
       have hm:=OrderedRing.mul_le_mul_of_nonneg_right ht (show 0≤shape E q r/r by grind)
       grind
     · have hh:=OrderedRing.mul_le_mul_of_nonneg_right (show -q≤1 by grind) (show 0≤shape E q r/r by grind)
       grind
 · intro h
   unfold prime
   rw[if_neg (by grind)]
   by_cases h2:r≤2
   · rw[if_pos h2]
     have he:r=2:=by grind
     have hθ:θ q r= -q:=by unfold θ;grind
     rw[hθ]
   · rw[if_neg h2]
theorem trap_matrix_bound (E:PowerData K)(n:Nat)(e:Nat→K)(a b t r:K)
 (hd:1≤(n:K))(ha:0≤a)(hb:0<b)(ht:0≤t)(ht1:t≤1)(hr:0<r)
 (hc:t=0∨2≤r)(he:sumN n (fun i=>e i*e i)=1):
 let q:=((n:K)-1)*a
 let α:=(1-t)*b+t
 let β:=(1-t)*b+t*a
 contract n (proj e β (α-β)) (proj e (shape E q r/r) (prime E q r-shape E q r/r))/((n:K)*b)≤1:=by
 dsimp
 let q:=((n:K)-1)*a
 have hq:0≤q:=OrderedRing.mul_nonneg (by grind) ha
 have h:=prime_bounds E q r hq hr
 rw[radial_contraction _ _ _ _ _ _ he]
 apply trap_interpolation _ _ _ _ _ _ hd hb ht ht1 h.2.1 h.1
 rcases hc with hc|hc
 · exact Or.inl hc
 · right
   have h1:=h.2.2 hc
   unfold q at *
   grind
end LinearTraps
#print axioms LinearTraps.shape_bounds
#print axioms LinearTraps.prime_bounds
#print axioms LinearTraps.trap_matrix_bound

