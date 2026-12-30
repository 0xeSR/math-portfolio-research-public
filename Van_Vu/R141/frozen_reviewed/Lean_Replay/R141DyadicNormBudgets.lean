
import R141DyadicEnvelopeBudgets
namespace R141DyadicNormBudgets
open Lean.Grind SmartRealCompactness R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141CapSupport R141RationalMoments R141PositiveRoots R141Admissible R141WeightedNorm R141L2 R141DyadicEnvelopeBudgets
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem integrated_linear_dyadic {X:Type}(P:Volume X K){n:Nat}(F:Fin n→X→K)(hF:∀i,P.valid (F i))
 (C:K)(hC:0≤C)(h:∀i,P.I (F i)≤C*power ((2:K)⁻¹) i.val):
 P.I (fun x=>sumV (fun i=>F i x))≤2*C:=by
 rw[finite_sum_integral P _ hF]
 have hh:=sum_le (fun i=>P.I (F i)) _ h
 rw[sumV_scale] at hh
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left (dyadic_weight_sum (K:=K) n) hC
 grind
theorem integrated_norm_dyadic {X:Type}(P:Volume X K)(w:X→K)(hw:P.valid w)(hn:∀x,0≤w x)
 {n:Nat}(F:Fin n→X→K)(hF:∀i,P.valid (F i))(C:K)(hC:0≤C)
 (h:∀i,energy P w (F i)≤(C*power ((2:K)⁻¹) i.val)*(C*power ((2:K)⁻¹) i.val)):
 energy P w (fun x=>sumV (fun i=>F i x))≤(2*C)*(2*C):=by
 let a:Fin n→K:=fun i=>C*power ((2:K)⁻¹) i.val
 have ha:∀i,0≤a i:=fun i=>OrderedRing.mul_nonneg hC (Std.le_of_lt (R141PoissonAnalytic.power_positive _ (by grind) _))
 have hA:=weighted_sum_energy P w hw hn F hF a ha h
 have hSum:sumV a≤2*C:=by
   unfold a;rw[sumV_scale]
   have h:=OrderedRing.mul_le_mul_of_nonneg_left (dyadic_weight_sum (K:=K) n) hC
   grind
 have hS0:=nonneg_sum a ha
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hSum hS0
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hSum (show 0≤2*C by grind)
 grind
theorem pRoot_nonneg (sup:SupExists (K:=K))(d:Nat)(x:K)(hx:0≤x):0≤pRoot sup d x:=by
 unfold pRoot
 exact R141MarkedEmptiness.power_nonneg _ (root_nonnegative sup _ (by omega) x hx) _
theorem pRoot_mono (sup:SupExists (K:=K))(d:Nat)(x y:K)(hx:0≤x)(hxy:x≤y):
 pRoot sup d x≤pRoot sup d y:=by
 unfold pRoot
 exact R141PoissonSeries.power_monotone _ _ (root_nonnegative sup _ (by omega) x hx) (root_mono_nonneg sup _ (by omega) x y hx hxy) _
theorem pRoot_mul (sup:SupExists (K:=K))(d:Nat)(x y:K)(hx:0<x)(hy:0<y):
 pRoot sup d (x*y)=pRoot sup d x*pRoot sup d y:=by
 unfold pRoot
 rw[root_mul sup _ (by omega) x y hx hy,power_product]
theorem pRoot_le_large (sup:SupExists (K:=K))(d:Nat)(x:K)(hx:1≤x):pRoot sup d x≤x:=by
 let r:=posRoot sup (2*denom d+1) x
 have hr:0<r:=(root_spec sup _ (by omega) x (by grind)).1
 have hR:power r (2*denom d+1)=x:=(root_spec sup _ (by omega) x (by grind)).2
 have h1:1≤r:=by
   have h:=root_mono sup (2*denom d+1) (by omega) 1 x (by grind) hx
   have h1:posRoot sup (2*denom d+1) (1:K)=1:=root_eq sup _ (by omega) 1 1 (by grind) (power_one _)
   rw[h1] at h
   exact h
 have hP:1≤power r (denom d+1):=by
   have h:=R141PoissonSeries.power_monotone 1 r (by grind) h1 (denom d+1)
   rwa[power_one] at h
 rw[show 2*denom d+1=denom d+(denom d+1) by omega,power_add] at hR
 have h:=OrderedRing.mul_le_mul_of_nonneg_left hP (Std.le_of_lt (R141PoissonAnalytic.power_positive r hr (denom d)))
 unfold pRoot
 change power r (denom d)≤x
 grind
end R141DyadicNormBudgets
#print axioms R141DyadicNormBudgets.integrated_linear_dyadic
#print axioms R141DyadicNormBudgets.integrated_norm_dyadic
#print axioms R141DyadicNormBudgets.pRoot_mono
#print axioms R141DyadicNormBudgets.pRoot_mul
#print axioms R141DyadicNormBudgets.pRoot_le_large

namespace R141DyadicNormBudgets
open Lean.Grind SmartRealCompactness R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141CapSupport R141RationalMoments R141PositiveRoots R141Admissible R141WeightedNorm R141L2 R141DyadicEnvelopeBudgets R141Gram
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem energy_scale_eq {X:Type}(P:Volume X K)(w f:X→K)(hw:P.valid w)(hf:P.valid f)(c:K):
 energy P w (fun x=>c*f x)=c*c*energy P w f:=by
 unfold energy
 have he:(fun x=>w x*((c*f x)*(c*f x)))=(fun x=>(c*c)*(w x*(f x*f x))):=by funext x;grind
 rw[he,P.linear_scale _ _ (P.mul _ _ hw (P.mul _ _ hf hf))]
theorem dyadic_gram_operator (sup:SupExists (K:=K)){X:Type}(P:Volume X K)(d n:Nat)
 (m:Fin n→Nat)(D:(i:Fin n)→Fin (m i)→X→Prop)(hD:∀i j,P.valid (indicator (D i j)))
 (hP:∀i,P.valid (fun x=>pPow sup d (countSet (K:=K) (D i) x)))
 (s C M H T:K)(hs:0<s)(hC:0≤C)(hM:0≤M)(hH:0<H)(hT:0≤T)
 (hm:∀i,(m i:K)≤H*power (2:K) i.val)
 (hVol:∀i j,vol P (D i j)≤C*(s*power (2:K) i.val))
 (hMoment:∀i,P.I (fun x=>pPow sup d (countSet (D i) x))≤M*(m i:K)*(s*power (2:K) i.val))
 (theta:Fin n→K)(hTheta:∀i,0≤theta i)(hDecay:∀i,theta i≤T*power ((2:K)⁻¹) (4*i.val))
 (f:X→K)(hf:P.valid f)(a:K)(ha:0≤a)(hE:energy P (fun _=>1) f≤a*a):
 let op:=fun i=>synthesize (fun j=>indicator (D i j)) (analysis P (fun _=>1) f (fun j=>indicator (D i j)))
 let R:=2*T*(C+M)*pRoot sup d H*s*a
 energy P (fun _=>1) (fun x=>sumV (fun i=>theta i*op i x))≤R*R:=by
 dsimp
 let g:Fin n→X→K:=fun i=>synthesize (fun j=>indicator (D i j)) (analysis P (fun _=>1) f (fun j=>indicator (D i j)))
 let R:K:=(C+M)*pRoot sup d H*s
 have hR:0≤R:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (pRoot_nonneg sup d H (by grind))) (by grind)
 have hR0:0≤T*R*a:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hT hR) ha
 have hG:∀i,P.valid (g i):=by
   intro i
   unfold g synthesize
   apply finite_sum_valid
   intro j
   exact P.scale _ _ (hD i j)
 have hPer:∀i,energy P (fun _=>1) (g i)≤(R*power (2:K) (2*i.val)*a)*(R*power (2:K) (2*i.val)*a):=by
   intro i
   let r:=power (2:K) i.val
   have hr:0<r:=R141PoissonAnalytic.power_positive (2:K) (by grind) _
   have hr1:1≤r:=by
     have h:=R141PoissonSeries.power_monotone (1:K) 2 (by grind) (by grind) i.val
     rw[power_one] at h
     exact h
   have hS:0<s*r:=OrderedRing.mul_pos hs hr
   have h1:=cap_gram_operator_pbound sup P d (D i) (hD i) (hP i) (s*r) C M hS hC hM (hVol i) (hMoment i) f hf
   let b:K:=(C+M)*pRoot sup d (m i:K)*(s*r)
   have hB0:0≤b:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (pRoot_nonneg sup d _ (nat_nonnegative _))) (by grind)
   have hB1:pRoot sup d (m i:K)≤pRoot sup d H*r:=by
     have h:=pRoot_mono sup d _ _ (nat_nonnegative (m i)) (hm i)
     change pRoot sup d (m i:K)≤pRoot sup d (H*r) at h
     rw[pRoot_mul sup d H r hH hr] at h
     exact Std.le_trans h (OrderedRing.mul_le_mul_of_nonneg_left (pRoot_le_large sup d r hr1) (pRoot_nonneg sup d H (by grind)))
   have hB2:=OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.mul_le_mul_of_nonneg_left hB1 (show 0≤C+M by grind)) (Std.le_of_lt hS)
   have hPow:power (2:K) (2*i.val)=r*r:=by
     rw[show 2*i.val=i.val+i.val by omega,power_add]
   have hB3:b≤R*power (2:K) (2*i.val):=by unfold b R;rw[hPow];grind
   have hBa:0≤b*a:=OrderedRing.mul_nonneg hB0 ha
   have hBa2:0≤R*power (2:K) (2*i.val)*a:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hR (Std.le_of_lt (R141PoissonAnalytic.power_positive _ (by grind) _))) ha
   have hBa3:=OrderedRing.mul_le_mul_of_nonneg_right hB3 ha
   have hSq1:=OrderedRing.mul_le_mul_of_nonneg_right hBa3 hBa
   have hSq2:=OrderedRing.mul_le_mul_of_nonneg_left hBa3 hBa2
   have hSq3:=OrderedRing.mul_le_mul_of_nonneg_left hE (sq_nonneg b)
   change energy P (fun _=>1) (g i)≤b*b*energy P (fun _=>1) f at h1
   have hSq:=Std.le_trans hSq1 hSq2
   have he:b*b*(a*a)=b*a*(b*a):=by grind
   unfold sq at hSq3
   rw[he] at hSq3
   exact Std.le_trans h1 (Std.le_trans hSq3 hSq)
 have hWeighted:∀i,energy P (fun _=>1) (fun x=>theta i*g i x)≤(T*R*a*power ((2:K)⁻¹) i.val)*(T*R*a*power ((2:K)⁻¹) i.val):=by
   intro i
   rw[energy_scale_eq P _ _ (P.const 1) (hG i)]
   let b:K:=R*power (2:K) (2*i.val)*a
   have hb:0≤b:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hR (Std.le_of_lt (R141PoissonAnalytic.power_positive _ (by grind) _))) ha
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (hDecay i) hb
   have hP:=power_product (2:K) ((2:K)⁻¹) (2*i.val)
   rw[show (2:K)*(2:K)⁻¹=1 by grind,power_one] at hP
   have hE4:4*i.val=2*i.val+2*i.val:=by omega
   rw[hE4,power_add] at h1
   have e:T*(power ((2:K)⁻¹) (2*i.val)*power ((2:K)⁻¹) (2*i.val))*b=T*R*a*power ((2:K)⁻¹) (2*i.val):=by
     unfold b
     calc
       _=(power (2:K) (2*i.val)*power ((2:K)⁻¹) (2*i.val))*(T*R*a*power ((2:K)⁻¹) (2*i.val)):=by grind
       _=_:=by rw[←hP];grind
   rw[e] at h1
   have hR2:=power_index_antitone ((2:K)⁻¹) (by grind) (by grind) i.val (2*i.val) (by omega)
   have hR3:=OrderedRing.mul_le_mul_of_nonneg_left hR2 hR0
   have hTot:=Std.le_trans h1 hR3
   have hc:0≤theta i*b:=OrderedRing.mul_nonneg (hTheta i) hb
   have hC0:0≤T*R*a*power ((2:K)⁻¹) i.val:=OrderedRing.mul_nonneg hR0 (Std.le_of_lt (R141PoissonAnalytic.power_positive _ (by grind) _))
   have hSq1:=OrderedRing.mul_le_mul_of_nonneg_right hTot hc
   have hSq2:=OrderedRing.mul_le_mul_of_nonneg_left hTot hC0
   have hL:=OrderedRing.mul_le_mul_of_nonneg_left (hPer i) (sq_nonneg (theta i))
   have hSq:=Std.le_trans hSq1 hSq2
   have he:theta i*theta i*(R*power (2:K) (2*i.val)*a*(R*power (2:K) (2*i.val)*a))=(theta i*b)*(theta i*b):=by unfold b;grind
   unfold sq at hL
   rw[he] at hL
   exact Std.le_trans hL hSq
 have h:=integrated_norm_dyadic P (fun _=>1) (P.const 1) (fun _=>by grind) (fun i x=>theta i*g i x) (fun i=>P.scale _ _ (hG i)) (T*R*a) hR0 hWeighted
 change energy P (fun _=>1) (fun x=>sumV (fun i=>theta i*g i x))≤_
 unfold R at h
 grind
end R141DyadicNormBudgets
#print axioms R141DyadicNormBudgets.dyadic_gram_operator

