
import R141ScaleLocalization
import R141DyadicEnvelopeBudgets
import R141ActualHullLocalization
namespace R141FlattenScaleNet
open Lean.Grind R141Polar R141Packing R141WetUpper R141ScaleLocalization R141Determinant R141PoissonAnalytic R141PoissonSeries R141Admissible R141CapSupport
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def addCase {X:Type}{m n:Nat}(a:Fin m→X)(b:Fin n→X):Fin (m+n)→X:=Fin.addCases (motive:=fun _=>X) a b
@[simp] theorem addCase_left {X:Type}{m n:Nat}(a:Fin m→X)(b:Fin n→X)(i:Fin m):
 addCase a b (Fin.castAdd n i)=a i:=Fin.addCases_left i
@[simp] theorem addCase_right {X:Type}{m n:Nat}(a:Fin m→X)(b:Fin n→X)(i:Fin n):
 addCase a b (Fin.natAdd m i)=b i:=Fin.addCases_right i
def totalSize : {n:Nat}→(Fin n→Nat)→Nat
 |0,_=>0
 |n+1,m=>totalSize (fun i:Fin n=>m i.castSucc)+m (Fin.last n)
def flatten {X:Type} : {n:Nat}→(m:Fin n→Nat)→((i:Fin n)→Fin (m i)→X)→Fin (totalSize m)→X
 |0,_,_,i=>Fin.elim0 i
 |n+1,m,f,i=>addCase (flatten (fun j:Fin n=>m j.castSucc) (fun j=>f j.castSucc)) (f (Fin.last n)) i
theorem flatten_contains {X:Type}{n:Nat}(m:Fin n→Nat)(f:(i:Fin n)→Fin (m i)→X):
 ∀i j,∃k:Fin (totalSize m),flatten m f k=f i j:=by
 induction n with
 |zero=>intro i;exact Fin.elim0 i
 |succ n ih=>
   intro i
   refine Fin.lastCases ?_ (fun l=>?_) i
   · intro j
     refine ⟨Fin.natAdd (totalSize (fun l:Fin n=>m l.castSucc)) j,?_⟩
     simp only[flatten]
     rw[addCase_right]
   · intro j
     obtain ⟨k,hk⟩:=ih (fun i:Fin n=>m i.castSucc) (fun i=>f i.castSucc) l j
     refine ⟨Fin.castAdd (m (Fin.last n)) k,?_⟩
     simp only[flatten]
     rw[addCase_left]
     exact hk
theorem flatten_all {X:Type}{n:Nat}(m:Fin n→Nat)(f:(i:Fin n)→Fin (m i)→X):
 ∀k:Fin (totalSize m),∃i j,flatten m f k=f i j:=by
 induction n with
 |zero=>intro k;exact Fin.elim0 k
 |succ n ih=>
   intro k
   refine Fin.addCases ?_ ?_ k
   · intro k
     obtain ⟨i,j,h⟩:=ih (fun i:Fin n=>m i.castSucc) (fun i=>f i.castSucc) k
     refine ⟨i.castSucc,j,?_⟩
     simp only[flatten]
     rw[addCase_left]
     exact h
   · intro j
     refine ⟨Fin.last n,j,?_⟩
     simp only[flatten]
     rw[addCase_right]
theorem flatten_comp {X Y:Type}{n:Nat}(m:Fin n→Nat)(f:(i:Fin n)→Fin (m i)→X)(g:X→Y):
 (fun k=>g (flatten m f k))=flatten m (fun i j=>g (f i j)):=by
 induction n with
 |zero=>funext k;exact Fin.elim0 k
 |succ n ih=>
   funext k
   refine Fin.addCases ?_ ?_ k
   · intro k
     simp only[flatten]
     rw[addCase_left,addCase_left]
     exact congrFun (ih (fun i:Fin n=>m i.castSucc) (fun i=>f i.castSucc)) k
   · intro k
     simp only[flatten]
     rw[addCase_right,addCase_right]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_add_cases {m n:Nat}(a:Fin m→K)(b:Fin n→K):
 sumV (addCase a b)=sumV a+sumV b:=by
 induction n with
 |zero=>
   have he:(addCase a b)=a:=by
     funext i
     have h:Fin.castAdd 0 i=i:=Fin.ext rfl
     calc
       _=addCase a b (Fin.castAdd 0 i):=by rw[h]
       _=a i:=addCase_left a b i
   rw[he]
   change sumV a=sumV a+0
   grind
 |succ n ih=>
   change sumV (fun i:Fin (m+n)=>addCase a b i.castSucc)+addCase a b (Fin.last (m+n))=
     sumV a+(sumV (fun i:Fin n=>b i.castSucc)+b (Fin.last n))
   have he:(fun i:Fin (m+n)=>addCase a b i.castSucc)=addCase a (fun j:Fin n=>b j.castSucc):=by
     funext i
     refine Fin.addCases ?_ ?_ i
     · intro j
       have h:(Fin.castAdd n j).castSucc=Fin.castAdd (n+1) j:=Fin.ext rfl
       rw[h,addCase_left,addCase_left]
     · intro j
       have h:(Fin.natAdd m j).castSucc=Fin.natAdd m j.castSucc:=Fin.ext rfl
       rw[h,addCase_right,addCase_right]
   have hLast:Fin.last (m+n)=Fin.natAdd m (Fin.last n):=Fin.ext rfl
   rw[he,ih,hLast,addCase_right]
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_flatten {n:Nat}(m:Fin n→Nat)(f:(i:Fin n)→Fin (m i)→K):
 sumV (flatten m f)=sumV (fun i=>sumV (f i)):=by
 induction n with
 |zero=>rfl
 |succ n ih=>
   change sumV (addCase (flatten (fun i:Fin n=>m i.castSucc) (fun i=>f i.castSucc)) (f (Fin.last n)))=sumV (fun i:Fin n=>sumV (f i.castSucc))+sumV (f (Fin.last n))
   rw[sum_add_cases,ih]
structure PerLevelEntry (X:Type)(q:Nat) where
 level:Nat
 D:X→Prop
 test:Fin q→X→Prop
def entries {X:Type}{n q:Nat}(m:Fin n→Nat)(D:(i:Fin n)→Fin (m i)→X→Prop)(test:(i:Fin n)→Fin (m i)→Fin q→X→Prop):
 Fin (totalSize m)→PerLevelEntry X q:=flatten m (fun i j=>PerLevelEntry.mk i.val (D i j) (test i j))
def flattenScaleNet {d q J:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(t:K)
 (m:Fin (J+1)→Nat)(D:(i:Fin (J+1))→Fin (m i)→V (K:=K) d→Prop)
 (test:(i:Fin (J+1))→Fin (m i)→Fin q→V (K:=K) d→Prop)
 (cover:∀j:Fin (J+1),∀u a,scaleHeight t j.val/2≤M.vol (Capped A u a)→M.vol (Capped A u a)≤scaleHeight t j.val→
   ∃i:Fin (m j),∃k:Fin q,(∀x,test j i k x→Capped A u a x)∧(∀x,Capped A u a x→D j i x)):
 ScaleNet (m:=totalSize m) (q:=q) (J:=J) M A t where
 level:=fun i=>(entries m D test i).level
 D:=fun i=>(entries m D test i).D
 test:=fun i=>(entries m D test i).test
 cover:=by
   intro j hj u a hlo hhi
   let Jj:Fin (J+1):=⟨j,by omega⟩
   obtain ⟨i,k,hK,hD⟩:=cover Jj u a hlo hhi
   obtain ⟨z,hz⟩:=flatten_contains m (fun i j=>PerLevelEntry.mk i.val (D i j) (test i j)) Jj i
   have he:entries m D test z=⟨Jj.val,D Jj i,test Jj i⟩:=hz
   refine ⟨z,?_,k,?_,?_⟩
   · rw[he]
   · rw[he];exact hK
   · rw[he];exact hD
end R141FlattenScaleNet
#print axioms R141FlattenScaleNet.sum_flatten
#print axioms R141FlattenScaleNet.flattenScaleNet

namespace R141FlattenScaleNet
open Lean.Grind R141Polar R141Packing R141WetUpper R141ScaleLocalization R141Determinant R141PoissonAnalytic R141PoissonSeries R141Admissible R141CapSupport SmartRealCompactness R141PositiveRoots R141ScaleExponential R141RealExponential R141DyadicEnvelopeBudgets R141MarkedOccupancy
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem total_size_cast {n:Nat}(m:Fin n→Nat):((totalSize m):K)=sumV (fun i=>(m i:K)):=by
 induction n with
 |zero=>change ((0:Nat):K)=0;grind
 |succ n ih=>
   change ((totalSize (fun i:Fin n=>m i.castSucc)+m (Fin.last n):Nat):K)=sumV (fun i:Fin n=>(m i.castSucc:K))+(m (Fin.last n):K)
   have h:=ih (fun i:Fin n=>m i.castSucc)
   grind
theorem pow_two_sum_le (n:Nat):sumV (fun i:Fin n=>power (2:K) i.val)≤power (2:K) n:=by
 induction n with
 |zero=>change (0:K)≤1;grind
 |succ n ih=>
   change sumV (fun i:Fin n=>power (2:K) i.val)+power (2:K) n≤2*power (2:K) n
   grind
theorem flattened_count_bound {J:Nat}(m:Fin (J+1)→Nat)(t lam V H:K)(_ht:0<t)(hLam:1≤lam)(hLT:lam*t=1)(hV:1≤V)(hVU:V≤lam)(hH:0≤H)
 (hCount:∀i,(m i:K)≤H*V*power (2:K) i.val)
 (hTop:t*power (2:K) J≤1/2):
 ((totalSize m+1:Nat):K)≤(H+1)*(lam*lam):=by
 have h1:=R141Packing.sum_le (fun i=>(m i:K)) (fun i=>H*V*power (2:K) i.val) hCount
 rw[←total_size_cast,sumV_scale] at h1
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left (pow_two_sum_le (K:=K) (J+1)) (OrderedRing.mul_nonneg hH (show 0≤V by grind))
 have h3:=Std.le_trans h1 h2
 have hTop2:=OrderedRing.mul_le_mul_of_nonneg_right hTop (show 0≤lam by grind)
 have he:t*power (2:K) J*lam=power (2:K) J:=by calc
   _=(lam*t)*power (2:K) J:=by grind
   _=_:=by rw[hLT];grind
 rw[he] at hTop2
 have h4:power (2:K) (J+1)≤lam:=by
   change 2*power (2:K) J≤lam
   have h:=OrderedRing.mul_le_mul_of_nonneg_left hTop2 (show 0≤(2:K) by grind)
   have he:(2:K)*(1/2*lam)=lam:=by grind
   rwa[he] at h
 have h5:=OrderedRing.mul_le_mul_of_nonneg_left h4 (OrderedRing.mul_nonneg hH (show 0≤V by grind))
 have h6:=OrderedRing.mul_le_mul_of_nonneg_left hVU hH
 have h7:=OrderedRing.mul_le_mul_of_nonneg_right h6 (show 0≤lam by grind)
 have h8:1≤lam*lam:=by have h:=OrderedRing.mul_le_mul_of_nonneg_right hLam (show 0≤lam by grind);grind
 grind
theorem scale_coefficient_decay (sup:SupExists (K:=K))(t c C q:K)(ht:0<t)(hc:0<c)(hC:0≤C)(hq:0≤q)
 (j:Nat)(mass rate:K)(hm0:0≤mass)(hm:mass≤C*t*power (2:K) j)(hRate:c*power (2:K) j≤rate):
 mass*(if j=0 then (1:K) else q*expReal sup (-rate/4))≤
 C*(1+q*power (5/(c/4)) 5)*t*power ((2:K)⁻¹) (4*j):=by
 classical
 have hc4:0<c/4:=by grind
 have hF:0≤power (5/(c/4)) 5:=Std.le_of_lt (R141PoissonAnalytic.power_positive _ (by
   have h:=OrderedRing.mul_pos (show (0:K)<5 by grind) (Field.IsOrdered.inv_pos_iff.mpr hc4);grind) _)
 have hP:0≤q*power (5/(c/4)) 5:=OrderedRing.mul_nonneg hq hF
 by_cases h:j=0
 · subst j
   rw[if_pos rfl]
   have hM:mass≤C*t:=by rw[show power (2:K) 0=1 by rfl] at hm;grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left (show 1≤1+q*power (5/(c/4)) 5 by grind) (OrderedRing.mul_nonneg hC (Std.le_of_lt ht))
   change mass*1≤C*(1+q*power (5/(c/4)) 5)*t*power ((2:K)⁻¹) 0
   rw[show power ((2:K)⁻¹) 0=1 by rfl]
   have e1:mass*1=mass:=by grind
   have e2:C*(1+q*power (5/(c/4)) 5)*t*1=(C*t)*(1+q*power (5/(c/4)) 5):=by grind
   rw[e1,e2]
   exact Std.le_trans hM (by grind)
 · rw[if_neg h]
   have hExp:=exp_monotone sup (-rate/4) (-(c/4*power (2:K) j)) (by
     have h:=OrderedRing.mul_le_mul_of_nonneg_right hRate (show 0≤(4:K)⁻¹ by grind);grind)
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hExp hq
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 hm0
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right hm (OrderedRing.mul_nonneg hq (Std.le_of_lt (exp_positive sup (-(c/4*power (2:K) j)))))
   have hB:=Std.le_trans h2 h3
   have hDec:=cap_scale_coefficient sup t (c/4) (Std.le_of_lt ht) hc4 j
   have h4:=OrderedRing.mul_le_mul_of_nonneg_left hDec (OrderedRing.mul_nonneg hC hq)
   have he:C*t*power (2:K) j*(q*expReal sup (-(c/4*power (2:K) j)))=(C*q)*(t*power (2:K) j*expReal sup (-(c/4*power (2:K) j))):=by grind
   rw[he] at hB
   have h5:=Std.le_trans hB h4
   have h6:=OrderedRing.mul_le_mul_of_nonneg_left (show q*power (5/(c/4)) 5≤1+q*power (5/(c/4)) 5 by grind)
     (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hC (Std.le_of_lt ht)) (Std.le_of_lt (R141PoissonAnalytic.power_positive ((2:K)⁻¹) (by grind) (4*j))))
   grind
theorem top_weight_decay (sup:SupExists (K:=K))(t lam c M q count rate:K)(ht:0<t)(hLam:0<lam)(hLT:lam*t=1)
 (hc:0<c)(_hM:0≤M)(hq:0≤q)(hN:0≤count)(hCount:count≤M*(lam*lam))(hRate:c*lam≤rate):
 count*q*expReal sup (-rate/4)≤M*q*power (16/c) 4*t*t:=by
 have hX:0<rate/4:=by have h:=OrderedRing.mul_pos hc hLam;grind
 have hB:0<c*lam/4:=by have h:=OrderedRing.mul_pos hc hLam;grind
 have hExp:=exp_monotone sup (-rate/4) (-(c*lam/4)) (by have h:=OrderedRing.mul_le_mul_of_nonneg_right hRate (show 0≤(4:K)⁻¹ by grind);grind)
 have hPow:=exp_inverse_power_bound sup (c*lam/4) hB 4 (by omega)
 have h:=Std.le_trans hExp hPow
 have hcI:c*c⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hlI:lam*lam⁻¹=1:=Field.mul_inv_cancel (by grind)
 have he:(4:K)/(c*lam/4)=(16/c)*t:=by
   have h1:(c*lam/4)*(c*lam/4)⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind
 have hCast:((4:Nat):K)=4:=by grind
 rw[hCast,he,power_product] at h
 have hP:0≤power (16/c) 4*power t 4:=OrderedRing.mul_nonneg (Std.le_of_lt (R141PoissonAnalytic.power_positive _ (by have h:=OrderedRing.mul_pos (show (0:K)<16 by grind) (Field.IsOrdered.inv_pos_iff.mpr hc);grind) _)) (Std.le_of_lt (R141PoissonAnalytic.power_positive _ ht _))
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left h (OrderedRing.mul_nonneg hN hq)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hCount hq
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right h2 hP
 have h4:=Std.le_trans h1 h3
 have hT:power t 4=t*t*t*t:=by simp only[power];grind
 rw[hT] at h4
 have heq:M*(lam*lam)*q*(power (16/c) 4*(t*t*t*t))=M*q*power (16/c) 4*t*t:=by
   calc
     _=(lam*t)*(lam*t)*(M*q*power (16/c) 4*t*t):=by grind
     _=_:=by rw[hLT];grind
 rw[heq] at h4
 exact h4
end R141FlattenScaleNet
#print axioms R141FlattenScaleNet.flattened_count_bound
#print axioms R141FlattenScaleNet.scale_coefficient_decay
#print axioms R141FlattenScaleNet.top_weight_decay

namespace R141FlattenScaleNet
open Lean.Grind R141Polar R141Packing R141WetUpper R141ScaleLocalization R141Determinant R141PoissonAnalytic R141PoissonSeries R141Admissible R141CapSupport SmartRealCompactness R141PositiveRoots R141ScaleExponential R141RealExponential R141DyadicEnvelopeBudgets R141MarkedOccupancy R141ActualHullLocalization
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem flattened_budget_domination (sup:SupExists (K:=K)){X:Type}{J q:Nat}(P:Volume X K)
 (m:Fin (J+1)→Nat)(D:(i:Fin (J+1))→Fin (m i)→X→Prop)(test:(i:Fin (J+1))→Fin (m i)→Fin q→X→Prop)
 (hD:∀i j,P.valid (indicator (D i j)))(t c C:K)(ht:0<t)(hc:0<c)(hC:0≤C)
 (hVol:∀i j,vol P (D i j)≤C*t*power (2:K) i.val)(top:K)
 (rate:Nat→K)(hRate:∀j,c*power (2:K) j≤rate j):
 let E:=entries m D test
 let w:=fun i=>if (E i).level=0 then (1:K) else (q:K)*expReal sup (-rate (E i).level/4)
 let theta:=fun j:Fin (J+1)=>C*(1+(q:K)*power (5/(c/4)) 5)*t*power ((2:K)⁻¹) (4*j.val)
 (∀x,capFirstBudget P (fun i=>(E i).D) w top x≤top+sumV (fun j=>theta j*countSet (D j) x))∧
 (∀x y,capSecondBudget P (fun i=>(E i).D) w top x y≤top+sumV (fun j=>theta j*sumV (fun i=>indicator (D j i) x*indicator (D j i) y))):=by
 dsimp
 let E:=entries m D test
 let w:=fun i=>if (E i).level=0 then (1:K) else (q:K)*expReal sup (-rate (E i).level/4)
 let theta:=fun j:Fin (J+1)=>C*(1+(q:K)*power (5/(c/4)) 5)*t*power ((2:K)⁻¹) (4*j.val)
 have hq:0≤(q:K):=nat_nonnegative q
 have hCoeff:∀j i,vol P (D j i)*(if j.val=0 then (1:K) else (q:K)*expReal sup (-rate j.val/4))≤theta j:=
   fun j i=>scale_coefficient_decay sup t c C (q:K) ht hc hC hq j.val (vol P (D j i)) (rate j.val) (vol_nonneg P _ (hD j i)) (hVol j i) (hRate j.val)
 constructor
 · intro x
   let g:PerLevelEntry X q→K:=fun e=>vol P e.D*indicator e.D x*(if e.level=0 then (1:K) else (q:K)*expReal sup (-rate e.level/4))
   have hEq:(fun i=>vol P (E i).D*indicator (E i).D x*w i)=flatten m (fun j i=>g ⟨j.val,D j i,test j i⟩):=
      flatten_comp m (fun j i=>PerLevelEntry.mk j.val (D j i) (test j i)) g
   change top+sumV (fun i=>vol P (E i).D*indicator (E i).D x*w i)≤_
   rw[hEq,sum_flatten]
   have hBound:∀j,sumV (fun i=>g ⟨j.val,D j i,test j i⟩)≤theta j*countSet (D j) x:=by
     intro j
     unfold g countSet
     rw[←sumV_scale]
     apply R141Packing.sum_le
     intro i
     have h:=OrderedRing.mul_le_mul_of_nonneg_right (hCoeff j i) (ind_pos (D j i) x)
     grind
   have h:=R141Packing.sum_le _ _ hBound
   grind
 · intro x y
   let g:PerLevelEntry X q→K:=fun e=>vol P e.D*indicator e.D x*indicator e.D y*(if e.level=0 then (1:K) else (q:K)*expReal sup (-rate e.level/4))
   have hEq:(fun i=>vol P (E i).D*indicator (E i).D x*indicator (E i).D y*w i)=flatten m (fun j i=>g ⟨j.val,D j i,test j i⟩):=
      flatten_comp m (fun j i=>PerLevelEntry.mk j.val (D j i) (test j i)) g
   change top+sumV (fun i=>vol P (E i).D*indicator (E i).D x*indicator (E i).D y*w i)≤_
   rw[hEq,sum_flatten]
   have hBound:∀j,sumV (fun i=>g ⟨j.val,D j i,test j i⟩)≤theta j*sumV (fun i=>indicator (D j i) x*indicator (D j i) y):=by
     intro j
     unfold g
     rw[←sumV_scale]
     apply R141Packing.sum_le
     intro i
     have h:=OrderedRing.mul_le_mul_of_nonneg_right (hCoeff j i) (OrderedRing.mul_nonneg (ind_pos (D j i) x) (ind_pos (D j i) y))
     grind
   have h:=R141Packing.sum_le _ _ hBound
   grind
end R141FlattenScaleNet
#print axioms R141FlattenScaleNet.flattened_budget_domination

