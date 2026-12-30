import R141FlattenScaleNet
import R141NormalizedMultiScaleIntegrals

namespace R141ActualFlatIntegrals
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141WeightedNorm R141DyadicEnvelopeBudgets R141DyadicNormBudgets R141PositiveRoots R141RationalMoments R141ActualHullNormal R141ActualHullLocalization R141CapSupport R141FlattenScaleNet R141MultiScaleBudgets R141RealExponential R141NormalizedMultiScaleIntegrals
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cap_budget_row_valid {X:Type}{n:Nat}(P:Volume X K)(D:Fin n→X→Prop)(hDflat:∀i,P.valid (indicator (D i)))(w:Fin n→K)(eps:K):
 let a:=capFirstBudget P D w eps
 let b:=capSecondBudget P D w eps
 P.valid a ∧ (∀y,P.valid (fun x=>a x*b x y)) ∧ P.valid (fun y=>P.I (fun x=>a x*b x y)):=by
 let a:=capFirstBudget P D w eps
 let b:=capSecondBudget P D w eps
 have hAv:P.valid a:=by
   unfold a capFirstBudget
   apply P.add _ _ (P.const _)
   apply finite_sum_valid
   intro i
   have h:P.valid (fun x=>vol P (D i)*indicator (D i) x*w i):=by
     have he:(fun x=>vol P (D i)*indicator (D i) x*w i)=(fun x=>(vol P (D i)*w i)*indicator (D i) x):=by funext x;grind
     rw[he];exact P.scale _ _ (hDflat i)
   exact h
 have hBv:∀y,P.valid (fun x=>a x*b x y):=by
   intro y
   apply P.mul _ _ hAv
   unfold b capSecondBudget
   apply P.add _ _ (P.const _)
   apply finite_sum_valid
   intro i
   have h:P.valid (fun x=>vol P (D i)*indicator (D i) x*indicator (D i) y*w i):=by
     have he:(fun x=>vol P (D i)*indicator (D i) x*indicator (D i) y*w i)=(fun x=>(vol P (D i)*indicator (D i) y*w i)*indicator (D i) x):=by funext x;grind
     rw[he];exact P.scale _ _ (hDflat i)
   exact h
 have hrowEq:∀y,P.I (fun x=>a x*b x y)=eps*P.I a+sumV (fun i=>vol P (D i)*w i*P.I (fun x=>a x*indicator (D i) x)*indicator (D i) y):=by
   intro y
   let f:Fin (n)→X→K:=fun i x=>(vol P (D i)*w i*indicator (D i) y)*(a x*indicator (D i) x)
   have hf:∀i,P.valid (f i):=fun i=>P.scale _ _ (P.mul _ _ hAv (hDflat i))
   have hS:=finite_sum_valid P.toDomain f hf
   have he:(fun x=>a x*b x y)=(fun x=>eps*a x+sumV (fun i=>f i x)):=by
     funext x;unfold b capSecondBudget
     unfold f
     have he:(fun i=>vol P (D i)*indicator (D i) x*indicator (D i) y*w i)=
       (fun i=>vol P (D i)*w i*indicator (D i) y*indicator (D i) x):=by funext i;grind
     change a x*(eps+sumV (fun i=>vol P (D i)*indicator (D i) x*indicator (D i) y*w i))=_
     rw[he]
     have he2:(fun i=>vol P (D i)*w i*indicator (D i) y*(a x*indicator (D i) x))=
       (fun i=>a x*(vol P (D i)*w i*indicator (D i) y*indicator (D i) x)):=by funext i;grind
     rw[he2,sumV_scale]
     grind
   rw[he,P.linear_add _ _ (P.scale eps _ hAv) hS,P.linear_scale _ _ hAv,finite_sum_integral P _ hf]
   congr 1;congr 1;funext i
   unfold f
   rw[P.linear_scale _ _ (P.mul _ _ hAv (hDflat i))]
   grind
 have hRow:P.valid (fun y=>P.I (fun x=>a x*b x y)):=by
   rw[funext hrowEq]
   apply P.add _ _ (P.const _)
   apply finite_sum_valid
   intro i
   exact P.scale _ _ (hDflat i)
 exact ⟨hAv,hBv,hRow⟩

noncomputable def flatWeights (sup:SupExists (K:=K)){X:Type}{J q:Nat}(c:K)(m:Fin (J+1)→Nat)
 (D:(i:Fin (J+1))→Fin (m i)→X→Prop)(test:(i:Fin (J+1))→Fin (m i)→Fin q→X→Prop)(i:Fin (totalSize m)):K:=
 open Classical in if (entries m D test i).level=0 then 1 else (q:K)*expReal sup (-(c*power (2:K) (entries m D test i).level)/4)
noncomputable def flatTop (sup:SupExists (K:=K)){J:Nat}(q:Nat)(c:K)(m:Fin (J+1)→Nat):K:=
 ((totalSize m+1:Nat):K)*(q:K)*expReal sup (-(c*power (2:K) J)/4)
noncomputable def flatFirst (sup:SupExists (K:=K)){X:Type}{J q:Nat}(P:Volume X K)(c:K)(m:Fin (J+1)→Nat)
 (D:(i:Fin (J+1))→Fin (m i)→X→Prop)(test:(i:Fin (J+1))→Fin (m i)→Fin q→X→Prop):X→K:=
 capFirstBudget P (fun i=>(entries m D test i).D) (flatWeights sup c m D test) (flatTop sup q c m)
noncomputable def flatSecond (sup:SupExists (K:=K)){X:Type}{J q:Nat}(P:Volume X K)(c:K)(m:Fin (J+1)→Nat)
 (D:(i:Fin (J+1))→Fin (m i)→X→Prop)(test:(i:Fin (J+1))→Fin (m i)→Fin q→X→Prop):X→X→K:=
 capSecondBudget P (fun i=>(entries m D test i).D) (flatWeights sup c m D test) (flatTop sup q c m)
set_option maxHeartbeats 700000 in
theorem actual_flat_integrated_budgets (sup:SupExists (K:=K)){X:Type}{d J q:Nat}
 (P:Volume X K)(hMass:P.I (fun _=>1)=1)
 (m:Fin (J+1)→Nat)(D:(i:Fin (J+1))→Fin (m i)→X→Prop)(test:(i:Fin (J+1))→Fin (m i)→Fin q→X→Prop)
 (hD:∀i j,P.valid (indicator (D i j)))
 (t lam V C H M2 Mp c:K)(ht:0<t)(ht1:t≤1)(hLam:1≤lam)(hLT:lam*t=1)(hV:1≤V)(hVU:V≤lam)
 (hC:0≤C)(hH:0<H)(hM2:0≤M2)(hMp:0≤Mp)(hc:0<c)
 (hTopL:1/4≤t*power (2:K) J)(hTopU:t*power (2:K) J≤1/2)
 (hm:∀i,(m i:K)≤H*V*power (2:K) i.val)
 (hVol:∀i j,vol P (D i j)≤C*t*power (2:K) i.val)
 (hMom2:∀i,P.I (fun x=>countSet (K:=K) (D i) x*countSet (D i) x)≤M2*(m i:K)*t*power (2:K) i.val)
 (hMomP:∀i,P.I (fun x=>pPow sup d (countSet (K:=K) (D i) x))≤Mp*(m i:K)*t*power (2:K) i.val)
 (hpN:∀i,P.valid (fun x=>pPow sup d (countSet (K:=K) (D i) x)))
 (hpSum:P.valid (fun x=>pPow sup d (sumV (fun i=>C*(1+(q:K)*power (5/(c/4)) 5)*t*power ((2:K)⁻¹) (4*i.val)*countSet (D i) x))))
 (hAp:P.valid (fun x=>pPow sup d (flatFirst sup P c m D test x))):
 let a:=flatFirst sup P c m D test
 let b:=flatSecond sup P c m D test
 let T:=C*(1+(q:K)*power (5/(c/4)) 5)
 let Ttop:=(H+1)*(q:K)*power (16/(c/4)) 4
 let C1:=Ttop+2*T*(C*H)
 let C2:=Ttop+2*T*(1+M2*H)
 let Cp:=pPow sup d 2*(pPow sup d Ttop+2*pPow sup d 2*pPow sup d T*(Mp*H))
 let Cr:=Ttop*C1+2*T*(C+Mp)*pRoot sup d H*C2
 P.I a≤C1*t*t*V∧
 P.I (fun x=>a x*a x)≤C2*C2*t*t*t*V∧
 P.I (fun x=>pPow sup d (a x))≤Cp*t*pPow sup d t*V∧
 P.I (fun y=>P.I (fun x=>a x*b x y)*P.I (fun x=>a x*b x y))≤Cr*Cr*t*t*t*t*t*t*t*V*(pRoot sup d V*pRoot sup d V):=by
 dsimp
 classical
 let a:=flatFirst sup P c m D test
 let b:=flatSecond sup P c m D test
 let E:=entries m D test
 let w:=flatWeights sup c m D test
 let eps:=flatTop sup q c m
 let T:=C*(1+(q:K)*power (5/(c/4)) 5)
 let Ttop:=(H+1)*(q:K)*power (16/(c/4)) 4
 let θ:=fun i:Fin (J+1)=>T*t*power ((2:K)⁻¹) (4*i.val)
 have hq:0≤(q:K):=nat_nonnegative q
 have hc4:0<c/4:=by grind
 have hT:0≤T:=by
   have h:=R141PoissonAnalytic.power_positive (5/(c/4)) (by have hh:=OrderedRing.mul_pos (show (0:K)<5 by grind) (Field.IsOrdered.inv_pos_iff.mpr hc4);grind) 5
   have hh:=OrderedRing.mul_nonneg hq (Std.le_of_lt h)
   unfold T;exact OrderedRing.mul_nonneg hC (by grind)
 have hTtop:0≤Ttop:=by
   have h:=R141PoissonAnalytic.power_positive (16/(c/4)) (by have hh:=OrderedRing.mul_pos (show (0:K)<16 by grind) (Field.IsOrdered.inv_pos_iff.mpr hc4);grind) 4
   exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hq) (Std.le_of_lt h)
 have hw:∀i,0≤w i:=by intro i;unfold w flatWeights;split;grind;exact OrderedRing.mul_nonneg hq (Std.le_of_lt (exp_positive sup _))
 have heps:0≤eps:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (nat_nonnegative _) hq) (Std.le_of_lt (exp_positive sup _))
 have hmTot:=flattened_count_bound m t lam V H ht hLam hLT hV hVU (by grind) hm hTopU
 have htRate:(c/4)*lam≤c*power (2:K) J:=by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hTopL (show 0≤lam by grind)
   have he:t*power (2:K) J*lam=power (2:K) J:=by grind
   rw[he] at h1
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 (Std.le_of_lt hc)
   grind
 have hepsB:eps≤Ttop*t*t:=top_weight_decay sup t lam (c/4) (H+1) (q:K) ((totalSize m+1:Nat):K) (c*power (2:K) J)
    ht (by grind) hLT hc4 (by grind) hq (nat_nonnegative _) hmTot htRate
 have htheta:∀i,0≤θ i:=fun i=>OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hT (by grind)) (Std.le_of_lt (R141PoissonAnalytic.power_positive _ (by grind) _))
 have hDflat:∀i,P.valid (indicator (E i).D):=by
   intro i
   obtain ⟨j,k,h⟩:=flatten_all m (fun j k=>PerLevelEntry.mk j.val (D j k) (test j k)) i
   have he:E i=PerLevelEntry.mk j.val (D j k) (test j k):=h
   rw[he]
   exact hD j k
 obtain ⟨ha,hb⟩:=cap_budgets_nonnegative P (fun i=>(E i).D) hDflat w eps hw heps
 obtain ⟨hAv,hBv,hRow⟩:=cap_budget_row_valid P (fun i=>(E i).D) hDflat w eps
 have hAB:=flattened_budget_domination sup P m D test hD t c C ht hc hC hVol eps (fun j=>c*power (2:K) j) (fun _=>Std.le_refl _)
 have hA1:∀x,a x≤eps+sumV (fun i=>θ i*countSet (D i) x):=hAB.1
 have hB1:∀x y,b x y≤eps+sumV (fun i=>θ i*sumV (fun j=>indicator (D i j) x*indicator (D i j) y)):=hAB.2
 exact normalized_multiscale_integrals sup P hMass m D hD t lam V C H M2 Mp T Ttop eps ht ht1 hLam hLT hV hVU hC hH hM2 hMp hT hTtop heps hepsB hm hVol hMom2 hMomP θ htheta (fun _=>Std.le_refl _) hpN hpSum a hAv ha hAp b (fun x y=>(hb x y).1) hBv hRow hA1 hB1
end R141ActualFlatIntegrals
#print axioms R141ActualFlatIntegrals.actual_flat_integrated_budgets
