import R141ContinuousFixedGrowth
import R141ActualFlatIntegrals
namespace R141FlatFixedGrowth
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141ReachableMarkBounds R141PoissonMarked R141PoissonCovariance R141MarkedEmptiness R141ScaleExponential R141ScaleLocalization R141CapSupport R141RealExponential R141MarkedLocalizationFourth R141Stein R141ActualHullLocalization R141LocalizationMoments R141FixedGatedMoments R141FixedMarkedEvents R141PolarMain R141PolarGeometry R141CapCutVolume R141FixedHullGrowth R141NestedSamples R141QuantizedMarks R141CapSignatureQuantization R141HullVarianceLimit R141SignatureHullNormal R141BodyVolumeVariance SmartMatrixLimit SmartCompactSequence R141ContinuousFixedGrowth R141FlattenScaleNet R141ActualFlatIntegrals R141RationalMoments R141PositiveRoots
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem fixed_rate_half_bound (c lam p:K)(j r:Nat)(_hc:0<c)(hp:0≤p)(hr:lam≤2*(r:K))
 (hMass:c*power (2:K) j≤p*lam):
 (c/2)*power (2:K) j≤(r:K)*p:=by
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hr hp
 grind
theorem one_nonnegative : (0:K)≤1 := by grind
theorem growth_bound_add (x y u v k:K)(h1:x≤y)(h2:u≤v)(hk:0≤k):k*x+k*k*u≤k*y+k*k*v:=by
 have hA:=OrderedRing.mul_le_mul_of_nonneg_left h1 hk
 have hB:=OrderedRing.mul_le_mul_of_nonneg_left h2 (sq_nonneg k)
 unfold sq at hB
 grind
set_option maxHeartbeats 1000000 in
theorem actual_flat_continuous_fixed_growth (sup:SupExists (K:=K)){X:Type}{d q J:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hCvx:Convex A)
 (R C C':K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (S:SliceVolumeModel d K (R+(d:K)) C')
 (Pmark:Expectation X K)(embed:X→V (K:=K) d)(hEmbed:∀x,A (embed x))
 (hPA:(pullbackVolume Pmark embed).valid (indicator A))
 (hHull:∀S,Reach A S→(pullbackVolume Pmark embed).valid (indicator (Hull S)))
 (hSlice:∀k (ys:Fin k→X),vol (pullbackVolume Pmark embed) (Hull (TupleSet (fun i=>embed (ys i))))=S.vol (Hull (TupleSet (fun i=>embed (ys i)))))
 (t lam VN CB H M2 Mp c:K)(ht:0<t)(ht1:t≤1)(hLam:1≤lam)(hLT:lam*t=1)(htA:t<M.vol A)(hTop:scaleHeight t J<M.vol A)
 (hV:1≤VN)(hVU:VN≤lam)(hCB:0≤CB)(hH:0<H)(hM2:0≤M2)(hMp:0≤Mp)(hc:0<c)
 (hTopL:1/4≤t*power (2:K) J)(hTopU:t*power (2:K) J≤1/2)
 (m:Fin (J+1)→Nat)(D:(i:Fin (J+1))→Fin (m i)→V (K:=K) d→Prop)
 (test:(i:Fin (J+1))→Fin (m i)→Fin q→V (K:=K) d→Prop)
 (cover:∀j:Fin (J+1),∀u a,scaleHeight t j.val/2≤M.vol (Capped A u a)→M.vol (Capped A u a)≤scaleHeight t j.val→
   ∃i:Fin (m j),∃k:Fin q,(∀x,test j i k x→Capped A u a x)∧(∀x,Capped A u a x→D j i x))
 (i0:Fin d)(hD:∀i j,(pullbackVolume Pmark embed).valid (indicator (D i j)))
 (hq:0<q)(hTestValid:∀i j k,Pmark.valid (indicator (fun x=>test i j k (embed x))))
 (hTest:∀i j k,c*power (2:K) i.val≤Pmark.E (indicator (fun x=>test i j k (embed x)))*lam)
 (hm:∀i,(m i:K)≤H*VN*power (2:K) i.val)
 (hVol:∀i j,vol (pullbackVolume Pmark embed) (D i j)≤CB*t*power (2:K) i.val)
 (hMom2:∀i,(pullbackVolume Pmark embed).I (fun x=>countSet (K:=K) (D i) x*countSet (D i) x)≤M2*(m i:K)*t*power (2:K) i.val)
 (hMomP:∀i,(pullbackVolume Pmark embed).I (fun x=>pPow sup d (countSet (K:=K) (D i) x))≤Mp*(m i:K)*t*power (2:K) i.val)
 (hpN:∀i,(pullbackVolume Pmark embed).valid (fun x=>pPow sup d (countSet (K:=K) (D i) x)))
 (hpSum:(pullbackVolume Pmark embed).valid (fun x=>pPow sup d (sumV (fun i=>CB*(1+(q:K)*power (5/((c/2)/4)) 5)*t*power ((2:K)⁻¹) (4*i.val)*countSet (D i) x))))
 (hAp:(pullbackVolume Pmark embed).valid (fun x=>pPow sup d (flatFirst sup (pullbackVolume Pmark embed) (c/2) m D test x)))
 (N:Nat→Nat)(Q:(n:Nat)→X→Fin (N n))(rep:(n:Nat)→Fin (N n)→X)(hQ:∀n i,Pmark.valid (fiberInd (Q n) i))
 (e:Nat→K)(he:∀n,0≤e n)(he1:∀n,e n≤1)(he0:Conv e 0)(hNear:∀n x,CoordNear (e n) (embed x) (embed (rep n (Q n x))))
 (hSD:∀n i j x,D i j (embed (rep n (Q n x)))↔D i j (embed x))
 (hST:∀n i j l x,test i j l (embed (rep n (Q n x)))↔test i j l (embed x))
 (r k:Nat)(hr:lam≤2*(r:K))
 (hAdm:tupleAdmissible Pmark (k+r) (hullGrowthTerm (pullbackVolume Pmark embed) A embed r k)):
 let T:=CB*(1+(q:K)*power (5/((c/2)/4)) 5)
 let Ttop:=(H+1)*(q:K)*power (16/((c/2)/4)) 4
 let C1:=Ttop+2*T*(CB*H)
 let C2:=Ttop+2*T*(1+M2*H)
 tupleAverage Pmark (k+r) (hullGrowthTerm (pullbackVolume Pmark embed) A embed r k)≤
 (k:K)*(C2*C2*t*t*t*VN)+(k:K)*(k:K)*(C1*t*t*VN)*(C1*t*t*VN):=by
 dsimp
 classical
 let P:=pullbackVolume Pmark embed
 let net:=flattenScaleNet M A t m D test cover
 let rate:=fun i:Fin (totalSize m)=>(c/2)*power (2:K) (net.level i)
 let topRate:=(c/2)*power (2:K) J
 have hNetD:∀i,P.valid (indicator (net.D i)):=by
   intro i
   obtain ⟨j,k,h⟩:=flatten_all m (fun j k=>PerLevelEntry.mk j.val (D j k) (test j k)) i
   change P.valid (indicator (entries m D test i).D)
   change entries m D test i=PerLevelEntry.mk j.val (D j k) (test j k) at h
   rw[h];exact hD j k
 have hNetSD:∀n i x,net.D i (embed (rep n (Q n x)))↔net.D i (embed x):=by
   intro n i x
   obtain ⟨j,k,h⟩:=flatten_all m (fun j k=>PerLevelEntry.mk j.val (D j k) (test j k)) i
   change (entries m D test i).D (embed (rep n (Q n x)))↔(entries m D test i).D (embed x)
   change entries m D test i=PerLevelEntry.mk j.val (D j k) (test j k) at h
   rw[h];exact hSD n j k x
 have hNetST:∀n i l x,net.test i l (embed (rep n (Q n x)))↔net.test i l (embed x):=by
   intro n i l x
   obtain ⟨j,k,h⟩:=flatten_all m (fun j k=>PerLevelEntry.mk j.val (D j k) (test j k)) i
   change (entries m D test i).test l (embed (rep n (Q n x)))↔(entries m D test i).test l (embed x)
   change entries m D test i=PerLevelEntry.mk j.val (D j k) (test j k) at h
   rw[h];exact hST n j k l x
 have hc2:0<c/2:=by grind
 have hRate:∀i,0≤rate i:=fun i=>Std.le_of_lt (OrderedRing.mul_pos hc2 (R141PoissonAnalytic.power_positive _ (by grind) _))
 have hTopRate:0≤topRate:=Std.le_of_lt (OrderedRing.mul_pos hc2 (R141PoissonAnalytic.power_positive _ (by grind) _))
 have hNetMass:∀i l,rate i≤(r:K)*Pmark.E (indicator (fun x=>net.test i l (embed x))):=by
   intro i l
   obtain ⟨j,k,h⟩:=flatten_all m (fun j k=>PerLevelEntry.mk j.val (D j k) (test j k)) i
   change (c/2)*power (2:K) (entries m D test i).level≤(r:K)*Pmark.E (indicator (fun x=>(entries m D test i).test l (embed x)))
   change entries m D test i=PerLevelEntry.mk j.val (D j k) (test j k) at h
   rw[h]
   have hp0:=Pmark.monotone _ _ (Pmark.const 0) (hTestValid j k l) (fun x=>ind_pos _ _)
   rw[E_const Pmark] at hp0
   exact fixed_rate_half_bound c lam _ j.val r hc hp0 hr (hTest j k l)
 have hRateTop:∀i,net.level i=J→topRate≤rate i:=by
   intro i hi;unfold rate topRate;rw[hi];exact Std.le_refl _
 have hA1:vol P A=1:=by
   change Pmark.E (fun x=>indicator A (embed x))=1
   have he:(fun x=>indicator (K:=K) A (embed x))=(fun _=>1):=by funext x;exact ind_eq_one _ _ (hEmbed x)
   rw[he,Pmark.norm]
 have hG:=actual_continuous_fixed_growth sup M A hAv hCvx R C C' hR hC hBox F MF S t ht htA hTop net i0 P hPA hA1 Pmark.norm hNetD hHull Pmark embed hEmbed hSlice N Q rep hQ e he he1 he0 hNear hNetSD hNetST r k hq rate topRate hRate hTopRate hNetMass hRateTop hAdm
 have hBud:=actual_flat_integrated_budgets sup P Pmark.norm m D test hD t lam VN CB H M2 Mp (c/2) ht ht1 hLam hLT hV hVU hCB hH hM2 hMp hc2 hTopL hTopU hm hVol hMom2 hMomP hpN hpSum hAp
 let a:=flatFirst sup P (c/2) m D test
 let T:=CB*(1+(q:K)*power (5/((c/2)/4)) 5)
 let Ttop:=(H+1)*(q:K)*power (16/((c/2)/4)) 4
 let C1:=Ttop+2*T*(CB*H)
 let C2:=Ttop+2*T*(1+M2*H)
 have hG':tupleAverage Pmark (k+r) (hullGrowthTerm P A embed r k)≤(k:K)*P.I (fun x=>a x*a x)+(k:K)*(k:K)*(P.I a*P.I a):=hG
 have hA0:0≤P.I a:=by
   have hw:∀i,0≤flatWeights sup (c/2) m D test i:=by
     intro i
     unfold flatWeights
     split
     · exact one_nonnegative
     · exact OrderedRing.mul_nonneg (nat_nonnegative q) (Std.le_of_lt (exp_positive sup _))
   have ht0:0≤flatTop sup q (c/2) m:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (nat_nonnegative _) (nat_nonnegative _)) (Std.le_of_lt (exp_positive sup _))
   obtain ⟨ha,hb⟩:=cap_budgets_nonnegative P net.D hNetD (flatWeights sup (c/2) m D test) (flatTop sup q (c/2) m) hw ht0
   obtain ⟨hAv,hBv,hRow⟩:=cap_budget_row_valid P net.D hNetD (flatWeights sup (c/2) m D test) (flatTop sup q (c/2) m)
   have h:=P.monotone _ _ (P.const 0) hAv ha
   have h0:P.I (fun _=>0)=0:=E_const Pmark 0
   rwa[h0] at h
 have hA1':P.I a≤C1*t*t*VN:=hBud.1
 have hA2:P.I (fun x=>a x*a x)≤C2*C2*t*t*t*VN:=hBud.2.1
 have hSq:P.I a*P.I a≤(C1*t*t*VN)*(C1*t*t*VN):=by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hA1' hA0
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right hA1' (Std.le_trans hA0 hA1')
   exact Std.le_trans h1 h2
 apply Std.le_trans hG'
 have h:=growth_bound_add _ _ _ _ (k:K) hA2 hSq (nat_nonnegative k)
 have he:(k:K)*(k:K)*(C1*t*t*VN)*(C1*t*t*VN)=(k:K)*(k:K)*((C1*t*t*VN)*(C1*t*t*VN)):=by simp only [Semiring.mul_assoc]
 rw[he]
 exact h
end R141FlatFixedGrowth
#print axioms R141FlatFixedGrowth.actual_flat_continuous_fixed_growth

