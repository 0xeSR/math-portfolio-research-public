import Std
namespace JointAngular
open Lean.Grind
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def sum : (n:Nat) → (Fin n → K) → K
 | 0, _ => 0
 | n+1, f => f 0 + sum n (fun i => f i.succ)
theorem sum_nonneg {n:Nat} (f:Fin n→K)(h:∀i,0≤f i):0≤sum n f:=by
 induction n with
 | zero => simp [sum] <;> grind
 | succ n ih =>
   rw[sum]
   have h0:=h 0
   have ht:=ih (fun i=>f i.succ) (fun i=>h i.succ)
   grind
theorem sum_add {n:Nat} (f g:Fin n→K):sum n (fun i=>f i+g i)=sum n f+sum n g:=by
 induction n with
 | zero => simp [sum] <;> grind
 | succ n ih =>
   simp only [sum]
   rw[ih (fun i=>f i.succ) (fun i=>g i.succ)]
   grind
theorem sum_mul {n:Nat}(a:K)(f:Fin n→K):sum n (fun i=>a*f i)=a*sum n f:=by
 induction n with
 | zero => simp [sum] <;> grind
 | succ n ih =>
   simp only [sum]
   rw[ih (fun i=>f i.succ)]
   grind
theorem sum_le {n:Nat}(f g:Fin n→K)(h:∀i,f i≤g i):sum n f≤sum n g:=by
 induction n with
 | zero => simp [sum] <;> grind
 | succ n ih =>
   simp only [sum]
   have h0:=h 0
   have ht:=ih (fun i=>f i.succ) (fun i=>g i.succ) (fun i=>h i.succ)
   grind
theorem square_nonneg (x:K):0≤x*x:=by
 by_cases hx:0≤x
 · exact OrderedRing.mul_nonneg hx hx
 · have hn:0≤ -x:=by grind
   have h:=OrderedRing.mul_nonneg hn hn
   grind
def normSq {n:Nat}(x:Fin n→K):K:=sum n (fun i=>x i*x i)
def dot {n:Nat}(x y:Fin n→K):K:=sum n (fun i=>x i*y i)
theorem normSq_nonneg {n:Nat}(x:Fin n→K):0≤normSq x:=by
 apply sum_nonneg
 intro i
 exact square_nonneg (x i)
theorem scaled_young {n:Nat}(x y:Fin n→K)(a b:K):
 2*a*b*dot x y ≤ a*a*normSq x+b*b*normSq y:=by
 have hx:∀i:Fin n,2*a*b*(x i*y i)≤a*a*(x i*x i)+b*b*(y i*y i):=by
   intro i
   have h:=square_nonneg (a*x i-b*y i)
   grind
 have h:=sum_le (fun i=>2*a*b*(x i*y i)) (fun i=>a*a*(x i*x i)+b*b*(y i*y i)) hx
 rw[sum_mul,sum_add,sum_mul,sum_mul] at h
 exact h
theorem angular_block_pair {m n:Nat}(x:Fin m→K)(y z:Fin n→K)(s c g d:K)
 (hs:0<s)(hc:0<c)(hg:0<g)(hd:0≤d)
 (hNorm:normSq z≤g*g*normSq x):
 (2*d/(s*c))*dot y z - d*g*(normSq x/(c*c)+normSq y/(s*s))≤0:=by
 have h:=scaled_young y z (g*c) s
 have hs2:0<s*s:=OrderedRing.mul_pos hs hs
 have hc2:0<c*c:=OrderedRing.mul_pos hc hc
 have hsc:0<s*c:=OrderedRing.mul_pos hs hc
 have hgsc:0<g*s*c:=OrderedRing.mul_pos (OrderedRing.mul_pos hg hs) hc
 have hA:=OrderedRing.mul_le_mul_of_nonneg_left hNorm (Std.le_of_lt hs2)
 have hD:0<g*(s*s)*(c*c):=OrderedRing.mul_pos (OrderedRing.mul_pos hg hs2) hc2
 have hB:0≤d:=hd
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_left (show 2*(g*c)*s*dot y z≤(g*c)*(g*c)*normSq y+s*s*(g*g*normSq x) by grind) hd
 have hSI: s*s*(s*s)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hCI: c*c*(c*c)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hSCI: s*c*(s*c)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hclear:(2*d/(s*c)*dot y z-d*g*(normSq x/(c*c)+normSq y/(s*s)))*(g*(s*s)*(c*c))
      = d*(2*(g*c)*s*dot y z-(g*c)*(g*c)*normSq y-s*s*(g*g*normSq x)):=by
   rw[Field.div_eq_mul_inv,Field.div_eq_mul_inv,Field.div_eq_mul_inv]
   grind
 have hP:(2*d/(s*c)*dot y z-d*g*(normSq x/(c*c)+normSq y/(s*s)))*(g*(s*s)*(c*c))≤0:=by
   rw[hclear]
   grind
 by_cases hbad:2*d/(s*c)*dot y z-d*g*(normSq x/(c*c)+normSq y/(s*s))≤0
 · exact hbad
 have hpos:0<2*d/(s*c)*dot y z-d*g*(normSq x/(c*c)+normSq y/(s*s)):=by grind
 have hn:=OrderedRing.mul_pos hpos hD
 grind
end JointAngular
#print axioms JointAngular.scaled_young
#print axioms JointAngular.angular_block_pair

namespace JointAngular
open Lean.Grind
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem sum_zero (n:Nat):sum n (fun _=> (0:K))=0:=by
 induction n with
 | zero => rfl
 | succ n ih => simp [sum,ih]; grind
theorem sum_nonpos {n:Nat}(f:Fin n→K)(hf:∀i,f i≤0):sum n f≤0:=by
 have h:=sum_le f (fun _=>0) hf
 rwa[sum_zero] at h
theorem component_le_normSq {n:Nat}(x:Fin n→K)(i:Fin n):x i*x i≤normSq x:=by
 induction n with
 | zero => exact Fin.elim0 i
 | succ n ih =>
   rw[normSq,sum]
   refine Fin.cases ?_ (fun j=>?_) i
   · have h:=normSq_nonneg (fun j:Fin n=>x j.succ)
     unfold normSq at h
     grind
   · have h:=ih (fun k=>x k.succ) j
     unfold normSq at h
     have h0:=square_nonneg (x 0)
     grind
theorem normSq_eq_zero_component {n:Nat}(x:Fin n→K)(hx:normSq x≤0)(i:Fin n):x i=0:=by
 have h:=component_le_normSq x i
 by_cases hp:0<x i
 · have hh:=OrderedRing.mul_pos hp hp
   grind
 · by_cases hn:x i<0
   · have hneg:0< -x i:=by grind
     have hh:=OrderedRing.mul_pos hneg hneg
     grind
   · grind
theorem angular_block_all {m n:Nat}(x:Fin m→K)(y z:Fin n→K)(s c g d:K)
 (hs:0<s)(hc:0<c)(hg:0≤g)(hd:0≤d)
 (hNorm:normSq z≤g*g*normSq x):
 (2*d/(s*c))*dot y z - d*g*(normSq x/(c*c)+normSq y/(s*s))≤0:=by
 by_cases hp:0<g
 · exact angular_block_pair x y z s c g d hs hc hp hd hNorm
 · have he:g=0:=by grind
   have hz:normSq z≤0:=by rw[he] at hNorm;grind
   have hdot:dot y z=0:=by
     unfold dot
     have h: (fun i:Fin n=>y i*z i)=(fun _=>0):=by
       funext i;rw[normSq_eq_zero_component z hz i]; grind
     rw[h,sum_zero]
   rw[hdot,he]
   grind

def pweight (a b s c:K):K:=a*a-a*b*(s/c)
def qweight (a b s c:K):K:=a*a+a*b*(c/s)
theorem good_weight_bounds (a b s c:K)(ha:0≤a)(hb:0≤b)(hs:0<s)(hc:0<c)
 (hAngle:b*s≤a*c):0≤pweight a b s c ∧ pweight a b s c≤a*a:=by
 have hInv:0<c⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hc
 have h:=OrderedRing.mul_le_mul_of_nonneg_right hAngle (Std.le_of_lt hInv)
 have hCI:c*c⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h2: b*(s/c)≤a:=by
   rw[Field.div_eq_mul_inv]
   have he:b*(s*c⁻¹)=b*s*c⁻¹:=by grind
   have ha1:a*c*c⁻¹=a:=by
     calc
       _=a*(c*c⁻¹):=by grind
       _=a:=by rw[hCI];grind
   rw[he,←ha1]
   exact h
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left h2 ha
 have hS:0≤s/c:=by rw[Field.div_eq_mul_inv];exact OrderedRing.mul_nonneg (Std.le_of_lt hs) (Std.le_of_lt hInv)
 have h4:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hb) hS
 unfold pweight;grind
theorem bad_weight_nonneg (a b s c:K)(ha:0≤a)(hb:0≤b)(hs:0<s)(hc:0<c):
 0≤qweight a b s c:=by
 have hi:0<s⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hs
 have h:0≤c/s:=by rw[Field.div_eq_mul_inv];exact OrderedRing.mul_nonneg (Std.le_of_lt hc) (Std.le_of_lt hi)
 have h1:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hb) h
 have h2:=square_nonneg a
 unfold qweight;grind
theorem terminal_weights (a b:K)(ha:0<a)(hb:0<b)(hu:a*a+b*b=1):
 pweight a b a b=0 ∧ qweight a b a b=1:=by
 have haI:a*a⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hbI:b*b⁻¹=1:=Field.mul_inv_cancel (by grind)
 unfold pweight qweight
 rw[Field.div_eq_mul_inv,Field.div_eq_mul_inv]
 grind

def product : (n:Nat)→(Fin n→K)→K
 | 0,_=>1
 | n+1,f=>f 0*product n (fun i=>f i.succ)
theorem product_nonneg {n:Nat}(f:Fin n→K)(h:∀i,0≤f i):0≤product n f:=by
 induction n with
 | zero => simp [product];grind
 | succ n ih => rw[product];exact OrderedRing.mul_nonneg (h 0) (ih _ (fun i=>h i.succ))
theorem product_le {n:Nat}(f g:Fin n→K)(hf:∀i,0≤f i)(h:∀i,f i≤g i):product n f≤product n g:=by
 induction n with
 | zero => simp [product]
 | succ n ih =>
   rw[product,product]
   have htail:=ih (fun i=>f i.succ) (fun i=>g i.succ) (fun i=>hf i.succ) (fun i=>h i.succ)
   have h0:=h 0
   have hg0:0≤g 0:=Std.le_trans (hf 0) h0
   have hp:=product_nonneg (fun i=>f i.succ) (fun i=>hf i.succ)
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right h0 hp
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left htail hg0
   exact Std.le_trans h1 h2
theorem initial_product_bound {n:Nat}(a b s c:Fin n→K)(ha:∀i,0≤a i)(hb:∀i,0≤b i)
 (hs:∀i,0<s i)(hc:∀i,0<c i)(hAngle:∀i,b i*s i≤a i*c i):
 product n (fun i=>pweight (a i) (b i) (s i) (c i))≤product n (fun i=>a i*a i):=by
 apply product_le
 · intro i;exact (good_weight_bounds _ _ _ _ (ha i) (hb i) (hs i) (hc i) (hAngle i)).1
 · intro i;exact (good_weight_bounds _ _ _ _ (ha i) (hb i) (hs i) (hc i) (hAngle i)).2

-- Actual product of nonnegative weights for each other joint-test sector, expanded as sum
-- over independent paired blocks. z is the actual off-diagonal action on x, bounded by g.
theorem joint_sector_derivative {m n r:Nat}(x:Fin r→Fin m→K)(y z:Fin r→Fin n→K)
 (w:Fin r→K)(s c g d:K)(hs:0<s)(hc:0<c)(hg:0≤g)(hd:0≤d)
 (hw:∀i,0≤w i)(hNorm:∀i,normSq (z i)≤g*g*normSq (x i)):
 sum r (fun i=>w i*((2*d/(s*c))*dot (y i) (z i)-d*g*(normSq (x i)/(c*c)+normSq (y i)/(s*s))))≤0:=by
 apply sum_nonpos
 intro i
 have h:=angular_block_all (x i) (y i) (z i) s c g d hs hc hg hd (hNorm i)
 have h0:=OrderedRing.mul_le_mul_of_nonneg_left h (hw i)
 grind
theorem joint_all_generators_derivative {l m n r:Nat}
 (x:Fin l→Fin r→Fin m→K)(y z:Fin l→Fin r→Fin n→K)(w:Fin l→Fin r→K)
 (s c g d:Fin l→K)(hs:∀i,0<s i)(hc:∀i,0<c i)(hg:∀i,0≤g i)(hd:∀i,0≤d i)
 (hw:∀i j,0≤w i j)(hNorm:∀i j,normSq (z i j)≤g i*g i*normSq (x i j)):
 sum l (fun i=>sum r (fun j=>w i j*((2*d i/(s i*c i))*dot (y i j) (z i j)
      -d i*g i*(normSq (x i j)/(c i*c i)+normSq (y i j)/(s i*s i)))))≤0:=by
 apply sum_nonpos
 intro i
 exact joint_sector_derivative (x i) (y i) (z i) (w i) (s i) (c i) (g i) (d i) (hs i) (hc i) (hg i) (hd i) (hw i) (hNorm i)
end JointAngular
#print axioms JointAngular.angular_block_all
#print axioms JointAngular.good_weight_bounds
#print axioms JointAngular.terminal_weights
#print axioms JointAngular.initial_product_bound
#print axioms JointAngular.joint_all_generators_derivative

namespace JointAngular
open Lean.Grind
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem sum_swap {m n:Nat}(f:Fin m→Fin n→K):
 sum m (fun i=>sum n (f i))=sum n (fun j=>sum m (fun i=>f i j)):=by
 induction m with
 | zero => simp only [sum];rw[sum_zero]
 | succ m ih =>
   rw[sum]
   rw[ih (fun i=>f i.succ)]
   have hh:(fun j:Fin n=>sum (m+1) (fun i=>f i j))=(fun j=>f 0 j+sum m (fun i=>f i.succ j)):=by
     funext j;rfl
   rw[hh,sum_add]
def matVec {m n:Nat}(A:Fin m→Fin n→K)(x:Fin n→K):Fin m→K:=
 fun i=>sum n (fun j=>A i j*x j)
def transpose {m n:Nat}(A:Fin m→Fin n→K):Fin n→Fin m→K:=fun j i=>A i j
theorem dot_mat_transpose {m n:Nat}(A:Fin m→Fin n→K)(x:Fin m→K)(y:Fin n→K):
 dot x (matVec A y)=dot y (matVec (transpose A) x):=by
 unfold dot matVec transpose
 have h1:(fun i:Fin m=>x i*sum n (fun j=>A i j*y j))=(fun i=>sum n (fun j=>x i*(A i j*y j))):=by
   funext i;rw[sum_mul]
 have h2:(fun j:Fin n=>y j*sum m (fun i=>A i j*x i))=(fun j=>sum m (fun i=>y j*(A i j*x i))):=by
   funext j;rw[sum_mul]
 rw[h1,h2,sum_swap]
 have h3:(fun j:Fin n=>sum m (fun i=>x i*(A i j*y j)))=(fun j=>sum m (fun i=>y j*(A i j*x i))):=by
   funext j
   have h4:(fun i:Fin m=>x i*(A i j*y j))=(fun i=>y j*(A i j*x i)):=by funext i;grind
   rw[h4]
 rw[h3]
theorem dot_neg_mat {m n:Nat}(A:Fin m→Fin n→K)(x:Fin m→K)(y:Fin n→K):
 dot x (matVec (fun i j=> -A i j) y)= -dot x (matVec A y):=by
 unfold dot matVec
 have h1:∀i:Fin m,sum n (fun j=> -A i j*y j) = -sum n (fun j=>A i j*y j):=by
   intro i
   have h:(fun j:Fin n=> -A i j*y j)=(fun j=>(-1:K)*(A i j*y j)):=by funext j;grind
   rw[h,sum_mul];grind
 have h2:(fun i:Fin m=>x i*sum n (fun j=> -A i j*y j))=(fun i=>(-1:K)*(x i*sum n (fun j=>A i j*y j))):=by
   funext i;rw[h1];grind
 rw[h2,sum_mul]
 grind
theorem skew_diagonal_vanish {n:Nat}(A:Fin n→Fin n→K)(x:Fin n→K)
 (hSkew:∀i j,A j i= -A i j):dot x (matVec A x)=0:=by
 have he:transpose A=(fun i j=> -A i j):=by funext i j;exact hSkew i j
 have h:=dot_mat_transpose A x x
 rw[he,dot_neg_mat] at h
 grind
theorem commuting_diagonal_entry (a:K)(p q:Bool)
 (h:a*(if q then 1 else 0)=(if p then 1 else 0)*a)(hDiff:p≠q):a=0:=by
 cases p <;> cases q <;> simp_all <;> grind
theorem commuting_test_sparsity {l m:Nat}(test:Fin m→Fin l→Bool)(A:Fin m→Fin m→K)(k:Fin l)
 (h:∀i j t,t≠k→A i j*(if test j t then 1 else 0)=(if test i t then 1 else 0)*A i j):
 ∀i j t,t≠k→test i t≠test j t→A i j=0:=by
 intro i j t htk hd
 exact commuting_diagonal_entry (A i j) (test i t) (test j t) (h i j t htk) hd

theorem angular_weight_gap (a b s c:K)(hs:0<s)(hc:0<c)(hu:s*s+c*c=1):
 qweight a b s c-pweight a b s c=a*b/(s*c):=by
 have hSI:s*s⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hCI:c*c⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hSCI:s*c*(s*c)⁻¹=1:=Field.mul_inv_cancel (by have hp:=OrderedRing.mul_pos hs hc;grind)
 have hi:(s*c)⁻¹=s⁻¹*c⁻¹:=by
   have hx:(s*c)⁻¹*(s*c)=1:=by grind
   calc
     _=(s*c)⁻¹*(s*s⁻¹)*(c*c⁻¹):=by rw[hSI,hCI];grind
     _=s⁻¹*c⁻¹:=by grind
 unfold pweight qweight
 rw[Field.div_eq_mul_inv,Field.div_eq_mul_inv,Field.div_eq_mul_inv,hi]
 grind

theorem actual_block_derivative {m n:Nat}(A:Fin n→Fin m→K)(L:Fin m→Fin m→K)(R:Fin n→Fin n→K)
 (x:Fin m→K)(y:Fin n→K)(a b s c g:K)
 (ha:0≤a)(hb:0≤b)(hs:0<s)(hc:0<c)(hg:0≤g)(hu:s*s+c*c=1)
 (hL:∀i j,L j i= -L i j)(hR:∀i j,R j i= -R i j)
 (hNorm:normSq (matVec A x)≤g*g*normSq x):
  2*pweight a b s c*(dot x (matVec L x)+dot x (matVec (fun i j=> -transpose A i j) y))
 +2*qweight a b s c*(dot y (matVec R y)+dot y (matVec A x))
 -a*b*g*(normSq x/(c*c)+normSq y/(s*s))≤0:=by
 have hl:=skew_diagonal_vanish L x hL
 have hr:=skew_diagonal_vanish R y hR
 have ht:=dot_mat_transpose A y x
 have hn:=dot_neg_mat (transpose A) x y
 have hg0:=angular_weight_gap a b s c hs hc hu
 have hd:=OrderedRing.mul_nonneg ha hb
 have h:=angular_block_all x y (matVec A x) s c g (a*b) hs hc hg hd hNorm
 rw[hl,hr,hn,←ht]
 have hfactor:2*pweight a b s c*(0 + -dot y (matVec A x))+
     2*qweight a b s c*(0+dot y (matVec A x))=
     2*(qweight a b s c-pweight a b s c)*dot y (matVec A x):=by grind
 rw[hfactor,hg0]
 have he:2*(a*b/(s*c))=(2*(a*b)/(s*c)):=by
   rw[Field.div_eq_mul_inv,Field.div_eq_mul_inv];grind
 rw[he]
 exact h
end JointAngular
#print axioms JointAngular.dot_mat_transpose
#print axioms JointAngular.skew_diagonal_vanish
#print axioms JointAngular.commuting_test_sparsity
#print axioms JointAngular.actual_block_derivative

namespace JointAngular
open Lean.Grind
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def blockExpr {m n:Nat}(A:Fin n→Fin m→K)(L:Fin m→Fin m→K)(R:Fin n→Fin n→K)
 (x:Fin m→K)(y:Fin n→K)(a b s c g:K):K:=
  2*pweight a b s c*(dot x (matVec L x)+dot x (matVec (fun i j=> -transpose A i j) y))
 +2*qweight a b s c*(dot y (matVec R y)+dot y (matVec A x))
 -a*b*g*(normSq x/(c*c)+normSq y/(s*s))
theorem actual_joint_weighted_derivative {l r m n h:Nat}
 (A:Fin l→Fin r→Fin n→Fin m→K)(L:Fin l→Fin r→Fin m→Fin m→K)(R:Fin l→Fin r→Fin n→Fin n→K)
 (x:Fin l→Fin r→Fin m→K)(y:Fin l→Fin r→Fin n→K)
 (a b s c g:Fin l→K)(w:Fin l→Fin r→Fin h→K)
 (ha:∀i,0≤a i)(hb:∀i,0≤b i)(hs:∀i,0<s i)(hc:∀i,0<c i)(hg:∀i,0≤g i)
 (hu:∀i,s i*s i+c i*c i=1)(hw:∀i j k,0≤w i j k)
 (hL:∀i j u v,L i j v u= -L i j u v)(hR:∀i j u v,R i j v u= -R i j u v)
 (hNorm:∀i j,normSq (matVec (A i j) (x i j))≤g i*g i*normSq (x i j)):
 sum l (fun i=>sum r (fun j=>product h (w i j)*blockExpr (A i j) (L i j) (R i j) (x i j) (y i j) (a i) (b i) (s i) (c i) (g i)))≤0:=by
 apply sum_nonpos
 intro i
 apply sum_nonpos
 intro j
 have hn:0≤product h (w i j):=product_nonneg _ (hw i j)
 have hB:=actual_block_derivative (A i j) (L i j) (R i j) (x i j) (y i j) (a i) (b i) (s i) (c i) (g i)
   (ha i) (hb i) (hs i) (hc i) (hg i) (hu i) (hL i j) (hR i j) (hNorm i j)
 have h0:blockExpr (A i j) (L i j) (R i j) (x i j) (y i j) (a i) (b i) (s i) (c i) (g i)≤0:=hB
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left h0 hn
 grind
end JointAngular
#print axioms JointAngular.actual_joint_weighted_derivative
