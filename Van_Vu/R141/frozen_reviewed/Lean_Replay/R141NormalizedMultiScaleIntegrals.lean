
import R141MultiScaleBudgets
namespace R141NormalizedMultiScaleIntegrals
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141WeightedNorm R141DyadicEnvelopeBudgets R141DyadicNormBudgets R141PositiveRoots R141RationalMoments R141ActualHullNormal R141ActualHullLocalization R141CapSupport R141RealExponential
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def intensityVolume {X:Type}(P:Volume X K)(lam:K)(hLam:0≤lam):Volume X K where
 toDomain:=P.toDomain
 I:=fun f=>lam*P.I f
 linear_add:=by intro f g hf hg;rw[P.linear_add _ _ hf hg];grind
 linear_scale:=by intro c f hf;rw[P.linear_scale _ _ hf];grind
 monotone:=fun f g hf hg h=>OrderedRing.mul_le_mul_of_nonneg_left (P.monotone f g hf hg h) hLam
theorem intensity_normalized_row {X:Type}(P:Volume X K)(lam:K)(hLam:0≤lam)(a:X→K)(b:X→X→K)
 (hRow:P.valid (fun y=>P.I (fun x=>a x*b x y))):
 let I:=intensityVolume P lam hLam
 I.I (fun y=>I.I (fun x=>a x*b x y)*I.I (fun x=>a x*b x y))=
 lam*lam*lam*P.I (fun y=>P.I (fun x=>a x*b x y)*P.I (fun x=>a x*b x y)):=by
 dsimp [intensityVolume]
 have he:(fun y=>lam*P.I (fun x=>a x*b x y)*(lam*P.I (fun x=>a x*b x y)))=
   (fun y=>lam*lam*(P.I (fun x=>a x*b x y)*P.I (fun x=>a x*b x y))):=by funext y;grind
 rw[he,P.linear_scale _ _ (P.mul _ _ hRow hRow)]
 grind
theorem intensity_to_volume_bound {X:Type}(P:Volume X K)(lam t B:K)(ht:0<t)(hLam:0≤lam)(hLT:lam*t=1)(f:X→K)
 (h:(intensityVolume P lam hLam).I f≤B):P.I f≤t*B:=by
 have h':lam*P.I f≤B:=h
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h' (Std.le_of_lt ht)
 have he:t*(lam*P.I f)=P.I f:=by grind
 rwa[he] at h2

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem intensity_cancel_factor (lam t A B:K)(h:lam*t=1):lam*(A*t*B)=A*B:=by
 calc
   _=(lam*t)*(A*B):=by grind
   _=_:=by rw[h];grind
theorem level_count_times_power (m H V C:K)(j:Nat)(hC:0≤C)(hCount:m≤H*V*power (2:K) j):
 C*m*power (2:K) j≤C*H*V*power (2:K) (2*j):=by
 have h:=OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.mul_le_mul_of_nonneg_left hCount hC) (Std.le_of_lt (R141PoissonAnalytic.power_positive (2:K) (by grind) j))
 rw[show 2*j=j+j by omega,power_add]
 grind
theorem level_square_factor (M H V:K)(j:Nat)(hM:0≤M)(hH:0≤H)(hV:0≤V):
 M*H*V*power (2:K) (2*j)≤(1+M*H)*(1+M*H)*V*power (2:K) (2*j):=by
 have h1:0≤M*H:=OrderedRing.mul_nonneg hM hH
 have h2:=sq_nonneg (M*H)
 have h: M*H≤(1+M*H)*(1+M*H):=by unfold sq at h2;grind
 exact OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.mul_le_mul_of_nonneg_right h hV) (Std.le_of_lt (R141PoissonAnalytic.power_positive (2:K) (by grind) (2*j)))
end R141NormalizedMultiScaleIntegrals
#print axioms R141NormalizedMultiScaleIntegrals.intensity_normalized_row

namespace R141NormalizedMultiScaleIntegrals
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141WeightedNorm R141DyadicEnvelopeBudgets R141DyadicNormBudgets R141PositiveRoots R141RationalMoments R141ActualHullNormal R141ActualHullLocalization R141CapSupport R141MultiScaleBudgets
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
set_option maxHeartbeats 500000 in
theorem normalized_multiscale_integrals (sup:SupExists (K:=K)){X:Type}{d n:Nat}
 (P:Volume X K)(hMass:P.I (fun _=>1)=1)
 (m:Fin n→Nat)(D:(i:Fin n)→Fin (m i)→X→Prop)(hD:∀i j,P.valid (indicator (D i j)))
 (t lam V C H M2 Mp T Ttop eps:K)(ht:0<t)(ht1:t≤1)(hLam:1≤lam)(hLT:lam*t=1)(hV:1≤V)(hVU:V≤lam)
 (hC:0≤C)(hH:0<H)(hM2:0≤M2)(hMp:0≤Mp)(hT:0≤T)(hTtop:0≤Ttop)(heps:0≤eps)(hepsB:eps≤Ttop*t*t)
 (hm:∀i,(m i:K)≤H*V*power (2:K) i.val)
 (hVol:∀i j,vol P (D i j)≤C*t*power (2:K) i.val)
 (hMom2:∀i,P.I (fun x=>countSet (K:=K) (D i) x*countSet (D i) x)≤M2*(m i:K)*t*power (2:K) i.val)
 (hMomP:∀i,P.I (fun x=>pPow sup d (countSet (K:=K) (D i) x))≤Mp*(m i:K)*t*power (2:K) i.val)
 (theta:Fin n→K)(hTheta:∀i,0≤theta i)(hDecay:∀i,theta i≤T*t*power ((2:K)⁻¹) (4*i.val))
 (hpN:∀i,P.valid (fun x=>pPow sup d (countSet (K:=K) (D i) x)))
 (hpSum:P.valid (fun x=>pPow sup d (sumV (fun i=>theta i*countSet (D i) x))))
 (a:X→K)(hAv:P.valid a)(ha:∀x,0≤a x)(hAp:P.valid (fun x=>pPow sup d (a x)))
 (b:X→X→K)(hb:∀x y,0≤b x y)(hBv:∀y,P.valid (fun x=>a x*b x y))
 (hRow:P.valid (fun y=>P.I (fun x=>a x*b x y)))
 (hA1:∀x,a x≤eps+sumV (fun i=>theta i*countSet (D i) x))
 (hB1:∀x y,b x y≤eps+sumV (fun i=>theta i*sumV (fun j=>indicator (D i j) x*indicator (D i j) y))):
 let C1:=Ttop+2*T*(C*H)
 let C2:=Ttop+2*T*(1+M2*H)
 let Cp:=pPow sup d 2*(pPow sup d Ttop+2*pPow sup d 2*pPow sup d T*(Mp*H))
 let Cr:=Ttop*C1+2*T*(C+Mp)*pRoot sup d H*C2
 P.I a≤C1*t*t*V∧
 P.I (fun x=>a x*a x)≤C2*C2*t*t*t*V∧
 P.I (fun x=>pPow sup d (a x))≤Cp*t*pPow sup d t*V∧
 P.I (fun y=>P.I (fun x=>a x*b x y)*P.I (fun x=>a x*b x y))≤Cr*Cr*t*t*t*t*t*t*t*V*(pRoot sup d V*pRoot sup d V):=by
 dsimp
 let C1:=Ttop+2*T*(C*H)
 let C2:=Ttop+2*T*(1+M2*H)
 let Cp:=pPow sup d 2*(pPow sup d Ttop+2*pPow sup d 2*pPow sup d T*(Mp*H))
 let Cr:=Ttop*C1+2*T*(C+Mp)*pRoot sup d H*C2
 have hLam0:0≤lam:=by grind
 have hV0:0≤V:=by grind
 have hH0:0≤H:=Std.le_of_lt hH
 have ht0:0≤t:=Std.le_of_lt ht
 let μ:=intensityVolume P lam hLam0
 have hμ:μ.I (fun _=>1)=lam:=by change lam*P.I (fun _=>1)=lam;rw[hMass];grind
 have hNv:∀i,μ.valid (countSet (K:=K) (D i)):=fun i=>finite_sum_valid μ.toDomain _ (hD i)
 have hVolμ:∀i j,vol μ (D i j)≤C*power (2:K) i.val:=by
   intro i j
   have h:=OrderedRing.mul_le_mul_of_nonneg_left (hVol i j) hLam0
   change lam*vol P (D i j)≤_
   rw[intensity_cancel_factor lam t C (power (2:K) i.val) hLT] at h
   exact h
 have hMomPμ:∀i,μ.I (fun x=>pPow sup d (countSet (K:=K) (D i) x))≤Mp*(m i:K)*power (2:K) i.val:=by
   intro i
   have h:=OrderedRing.mul_le_mul_of_nonneg_left (hMomP i) hLam0
   rw[intensity_cancel_factor lam t (Mp*(m i:K)) (power (2:K) i.val) hLT] at h
   exact h
 have hL1:∀i,μ.I (countSet (K:=K) (D i))≤C*H*V*power (2:K) (2*i.val):=by
   intro i
   have h:=count_first_moment μ (D i) (hD i) (power (2:K) i.val) C (hVolμ i)
   exact Std.le_trans h (level_count_times_power (m i:K) H V C i.val hC (hm i))
 have hL2:∀i,μ.I (fun x=>countSet (K:=K) (D i) x*countSet (D i) x)≤(1+M2*H)*(1+M2*H)*V*power (2:K) (2*i.val):=by
   intro i
   have h:=OrderedRing.mul_le_mul_of_nonneg_left (hMom2 i) hLam0
   rw[intensity_cancel_factor lam t (M2*(m i:K)) (power (2:K) i.val) hLT] at h
   exact Std.le_trans (Std.le_trans h (level_count_times_power (m i:K) H V M2 i.val hM2 (hm i))) (level_square_factor M2 H V i.val hM2 hH0 hV0)
 have hLp:∀i,μ.I (fun x=>pPow sup d (countSet (K:=K) (D i) x))≤Mp*H*V*power (2:K) (2*i.val):=by
   intro i
   exact Std.le_trans (hMomPμ i) (level_count_times_power (m i:K) H V Mp i.val hMp (hm i))
 have hK2:0≤1+M2*H:=by have h:=OrderedRing.mul_nonneg hM2 hH0;grind
 have hMom:=multiscale_first_moments sup μ d n (fun i=>countSet (D i)) theta hNv (fun i x=>R141RationalMoments.count_nonnegative (D i) x) hTheta hpN hpSum t lam V T Ttop (C*H) (1+M2*H) (Mp*H) eps
   ht ht1 hLam0 hLT hμ hV hT hTtop (OrderedRing.mul_nonneg hC hH0) hK2 (OrderedRing.mul_nonneg hMp hH0) heps hepsB hDecay hL1 hL2 hLp a hAv ha hAp hA1
 have hC1:0≤C1:=by unfold C1;have h:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hT hC) hH0;grind
 have hC2:0≤C2:=by unfold C2;have h:=OrderedRing.mul_nonneg hT hK2;grind
 have hRowμ:μ.valid (fun y=>μ.I (fun x=>a x*b x y)):=P.scale lam _ hRow
 have hK:=multiscale_kernel_row_moment sup μ d n m D hD hpN t lam V T Ttop C1 C2 C Mp H eps ht hV hVU hLam0 hLT hμ hT hTtop hC1 hC2 hC hMp hH heps hepsB hm hVolμ hMomPμ theta hTheta hDecay a hAv ha hMom.1 hMom.2.1 b hb hBv hRowμ hB1
 have h1:=intensity_to_volume_bound P lam t _ ht hLam0 hLT a hMom.1
 have h2:=intensity_to_volume_bound P lam t _ ht hLam0 hLT (fun x=>a x*a x) hMom.2.1
 have h3:=intensity_to_volume_bound P lam t _ ht hLam0 hLT (fun x=>pPow sup d (a x)) hMom.2.2
 have hEq:=intensity_normalized_row P lam hLam0 a b hRow
 rw[hEq] at hK
 have ht3:0≤t*t*t:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ht0 ht0) ht0
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left hK ht3
 have he:t*t*t*(lam*lam*lam*P.I (fun y=>P.I (fun x=>a x*b x y)*P.I (fun x=>a x*b x y)))=P.I (fun y=>P.I (fun x=>a x*b x y)*P.I (fun x=>a x*b x y)):=by
   calc
     _=(lam*t)*(lam*t)*(lam*t)*P.I (fun y=>P.I (fun x=>a x*b x y)*P.I (fun x=>a x*b x y)):=by grind
     _=_:=by rw[hLT];grind
 rw[he] at h4
 have e1:t*(C1*t*V)=C1*t*t*V:=by grind
 have e2:t*((C2*t)*(C2*t)*V)=C2*C2*t*t*t*V:=by grind
 have e3:t*(Cp*pPow sup d t*V)=Cp*t*pPow sup d t*V:=by grind
 have e4:t*t*t*((Cr*t*t)*(Cr*t*t)*V*(pRoot sup d V*pRoot sup d V))=Cr*Cr*t*t*t*t*t*t*t*V*(pRoot sup d V*pRoot sup d V):=by grind
 change P.I a≤t*(C1*t*V) at h1
 change P.I (fun x=>a x*a x)≤t*((C2*t)*(C2*t)*V) at h2
 change P.I (fun x=>pPow sup d (a x))≤t*(Cp*pPow sup d t*V) at h3
 change P.I (fun y=>P.I (fun x=>a x*b x y)*P.I (fun x=>a x*b x y))≤t*t*t*((Cr*t*t)*(Cr*t*t)*V*(pRoot sup d V*pRoot sup d V)) at h4
 rw[e1] at h1;rw[e2] at h2;rw[e3] at h3;rw[e4] at h4
 exact ⟨h1,h2,h3,h4⟩
end R141NormalizedMultiScaleIntegrals
#print axioms R141NormalizedMultiScaleIntegrals.normalized_multiscale_integrals

