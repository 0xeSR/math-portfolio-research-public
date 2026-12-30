
import R141ActualHullNormal
import R141ExactSignatureBudgets
namespace R141SignatureHullNormal
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141ReachableMarkBounds R141PoissonMarked R141MarkedEmptiness R141MarkedOccupancy R141ScaleExponential R141ScaleLocalization R141CapCutVolume R141CapSupport R141RealExponential R141MarkedLocalizationFourth R141Stein R141ActualHullLocalization R141ActualHullNormal R141RationalMoments R141PositiveRoots R141Standardize R141Wasserstein R141GaussianSteinSolution R141GaussianIntegral R141ScalarStein R141CapSignatureQuantization R141QuantizedMarks
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem signature_normal_test_bound (sup:SupExists (K:=K)){X S:Type}{m:Nat}(Pgauss:TailIntegral K)
 (h:K→K)(hLip:∀x y,Bound (mag (y-x)) (h y-h x))
 (hk:∀w,0≤w→Pgauss.valid (kernel sup w))(htk:∀w,0≤w→Pgauss.valid (fun t=>t*kernel sup w t))
 (hl:∀w,0<w→Pgauss.valid (fun t=>t*linearKernel sup w t))(httk:Pgauss.valid (fun t=>t*t*rho sup t))
 (hhp:Pgauss.valid (fun t=>h t*rho sup t))(hhm:Pgauss.valid (fun t=>h (-t)*rho sup t))
 (Qgauss:TailPieces Pgauss (fun t=>(h t-normalMean sup Pgauss h)*rho sup t))
 (hv:∀x,Pgauss.valid (fun t=>(h (oriented x t)-normalMean sup Pgauss h)*kernel sup (mag x) t))
 (P:Expectation X K)(q:X→Fin m)(rep:Fin m→X)(hQ:∀i,P.valid (fiberInd q i))
 (ins:S→Fin m→S)(s:S)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L:K)(hL:0≤L)(G:S→K)(hG:UniformlyBounded G)(s0:K)(hs0:0<s0)
 (hVar:let p:=pushWeight P q
     s0*s0≤markedSingle sup p ins s L (fun z=>G z*G z)-(markedSingle sup p ins s L G)*(markedSingle sup p ins s L G))
 (d:Nat)(a:X→K)(b:X→X→K)
 (ha:∀x,0≤a x)(hb:∀x y,0≤b x y)(hba:∀x y,b x y≤a x)
 (hA:∀x,a (rep (q x))=a x)(hBleft:∀x y,b (rep (q x)) y=b x y)(hBright:∀x y,b x (rep (q y))=b x y)
 (hAf:∀i,fourth (markedExpectation sup (pushWeight P q) ins s (push_weights_sum P q hQ) (push_weight_nonneg P q hQ) L hL) (addOne ins G i)≤(a (rep i)*a (rep i))*(a (rep i)*a (rep i)))
 (hBf:∀i j,fourth (markedExpectation sup (pushWeight P q) ins s (push_weights_sum P q hQ) (push_weight_nonneg P q hQ) L hL) (secondAdd ins G i j)≤(b (rep i) (rep j)*b (rep i) (rep j))*(b (rep i) (rep j)*b (rep i) (rep j))):
 let p:=pushWeight P q
 let μ:=markedSingle sup p ins s L G
 let var:=markedSingle sup p ins s L (fun z=>G z*G z)-μ*μ
 let σ:=posRoot sup 2 var
 let Ap:=P.E (fun x=>pPow sup d (a x))
 let row:=P.E (fun y=>P.E (fun x=>a x*b x y)*P.E (fun x=>a x*b x y))
 let Sraw:=posRoot sup 2 (18*L*row)
 Bound (L*10*(s0⁻¹*s0⁻¹*Sraw+pPow sup d s0⁻¹*Ap))
   (markedSingle sup p ins s L (fun z=>h (σ⁻¹*(G z-μ)))-normalMean sup Pgauss h):=by
 dsimp
 let p:=pushWeight P q
 let A:=fun i=>a (rep i)
 let B:=fun i j=>b (rep i) (rep j)
 let μ:=markedSingle sup p ins s L G
 let var:=markedSingle sup p ins s L (fun z=>G z*G z)-μ*μ
 let σ:=posRoot sup 2 var
 let Ap:=P.E (fun x=>pPow sup d (a x))
 let row:=P.E (fun y=>P.E (fun x=>a x*b x y)*P.E (fun x=>a x*b x y))
 let Sraw:=posRoot sup 2 (18*L*row)
 have hp:=push_weights_sum P q hQ
 have hp0:=push_weight_nonneg P q hQ
 have hV:0<var:=by have h:=OrderedRing.mul_pos hs0 hs0;grind
 have hσ:0<σ:=(root_spec sup 2 (by omega) var hV).1
 have hσ2:σ*σ=var:=(root_two_square sup var (Std.le_of_lt hV)).2
 have hS0:s0≤σ:=nonneg_root_le s0 σ (by grind) (by grind) (by rw[hσ2];exact hVar)
 have hInv:σ⁻¹≤s0⁻¹:=inverse_order s0 σ hs0 hS0
 have hσi:0<σ⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hσ
 have hs0i:0<s0⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hs0
 have hExact:=exact_signature_integrated_budgets P q rep hQ a b (pPow sup d) hA hBleft hBright
 have hAp:0≤Ap:=by
   change 0≤P.E (fun x=>pPow sup d (a x))
   have h:=P.monotone (fun _=>0) _ (P.const 0) hExact.1 (fun x=>pPow_nonneg sup d _ (ha x))
   rwa[E_const P] at h
 have hRow:0≤row:=by
   change 0≤P.E (fun y=>P.E (fun x=>a x*b x y)*P.E (fun x=>a x*b x y))
   have h:=P.monotone (fun _=>0) _ (P.const 0) hExact.2.2.2.1 (fun y=>sq_nonneg _)
   rwa[E_const P] at h
 have hR0:0≤18*L*row:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hL) hRow
 have hS:=root_two_square sup (18*L*row) hR0
 have hRows:=finite_signature_row_budget P q rep hQ a b hA hBleft hBright ha hb hba
 have hBudget:2*L*sumV (fun j=>p j*(secondOrderBudget p A B j*secondOrderBudget p A B j))≤Sraw*Sraw:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_left hRows (show 0≤2*L by grind)
   change _≤Sraw*Sraw
   unfold Sraw
   rw[hS.2]
   have he:2*L*(9*row)=18*L*row:=by grind
   rw[←he]
   exact h
 have hNorm:=normalized_marked_gaussian_test sup Pgauss h hLip hk htk hl httk hhp hhm Qgauss hv p ins s hp hp0 hIns L hL G hG σ hσ hσ2.symm A B (fun i=>ha _) (fun i j=>hb _ _) hAf hBf d Sraw hS.1 hBudget
 have hExactP:sumV (fun i=>p i*pPow sup d (σ⁻¹*A i))=pPow sup d σ⁻¹*Ap:=by
   have he:(fun i=>p i*pPow sup d (σ⁻¹*A i))=(fun i=>pPow sup d σ⁻¹*(p i*pPow sup d (A i))):=by
     funext i;rw[pPow_mul sup d _ _ (by grind) (ha _)];grind
   rw[he,sumV_scale]
   congr 1
   exact hExact.2.1.symm
 have hInvSq:σ⁻¹*σ⁻¹≤s0⁻¹*s0⁻¹:=by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hInv (Std.le_of_lt hσi)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hInv (Std.le_of_lt hs0i)
   grind
 have hBound1:=OrderedRing.mul_le_mul_of_nonneg_right hInvSq hS.1
 have hBound2:=OrderedRing.mul_le_mul_of_nonneg_right (pPow_mono sup d _ _ (Std.le_of_lt hσi) hInv) hAp
 have hTotal:=OrderedRing.mul_le_mul_of_nonneg_left (show σ⁻¹*σ⁻¹*Sraw+pPow sup d σ⁻¹*Ap≤s0⁻¹*s0⁻¹*Sraw+pPow sup d s0⁻¹*Ap by grind) (show 0≤L*10 by grind)
 rw[hExactP] at hNorm
 exact bound_relax _ _ _ hNorm hTotal
end R141SignatureHullNormal
#print axioms R141SignatureHullNormal.signature_normal_test_bound

namespace R141SignatureHullNormal
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141ReachableMarkBounds R141PoissonMarked R141MarkedEmptiness R141MarkedOccupancy R141ScaleExponential R141ScaleLocalization R141CapCutVolume R141CapSupport R141RealExponential R141MarkedLocalizationFourth R141Stein R141ActualHullLocalization R141ActualHullNormal R141RationalMoments R141PositiveRoots R141Standardize R141Wasserstein R141GaussianSteinSolution R141GaussianIntegral R141ScalarStein R141CapSignatureQuantization R141QuantizedMarks
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cap_budget_signature {X Y:Type}{m N:Nat}(P:Volume Y K)(D:Fin m→Y→Prop)(w:Fin m→K)(top:K)
 (embed:X→Y)(q:X→Fin N)(rep:Fin N→X)
 (hSig:∀i x,D i (embed (rep (q x)))↔D i (embed x)):
 let a:=fun x=>capFirstBudget P D w top (embed x)
 let b:=fun x y=>capSecondBudget P D w top (embed x) (embed y)
 (∀x,a (rep (q x))=a x)∧(∀x y,b (rep (q x)) y=b x y)∧(∀x y,b x (rep (q y))=b x y):=by
 dsimp
 have hI:∀i x,indicator (K:=K) (D i) (embed (rep (q x)))=indicator (D i) (embed x):=by
   intro i x;classical
   by_cases h:D i (embed x)
   · rw[ind_eq_one _ _ ((hSig i x).mpr h),ind_eq_one _ _ h]
   · rw[ind_eq_zero _ _ (fun h'=>h ((hSig i x).mp h')),ind_eq_zero _ _ h]
 refine ⟨?_,?_,?_⟩
 · intro x;unfold capFirstBudget;congr 1;congr 1;funext i;rw[hI i x]
 · intro x y;unfold capSecondBudget;congr 1;congr 1;funext i;rw[hI i x]
 · intro x y;unfold capSecondBudget;congr 1;congr 1;funext i;rw[hI i y]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem signature_hit_mass {X Y:Type}{N:Nat}(P:Expectation X K)(embed:X→Y)(q:X→Fin N)(rep:Fin N→X)
 (hQ:∀i,P.valid (fiberInd q i))(E:Y→Prop)(hSig:∀x,E (embed (rep (q x)))↔E (embed x)):
 hitMass (pushWeight P q) (fun i=>embed (rep i)) E=P.E (indicator (fun x=>E (embed x))) :=by
 have hI:∀x,indicator (K:=K) (fun x=>E (embed x)) (rep (q x))=indicator (fun x=>E (embed x)) x:=by
   intro x;classical
   by_cases h:E (embed x)
   · rw[ind_eq_one (fun x=>E (embed x)) _ ((hSig x).mpr h),ind_eq_one (fun x=>E (embed x)) _ h]
   · rw[ind_eq_zero (fun x=>E (embed x)) _ (fun h'=>h ((hSig x).mp h')),ind_eq_zero (fun x=>E (embed x)) _ h]
 exact (invariant_pushforward P q rep hQ _ hI).2.symm
theorem actual_signature_hull_normal_bound (sup:SupExists (K:=K)){X:Type}{d m q J N:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hA:Convex A)
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (t:K)(ht:0<t)(htA:t<M.vol A)(hTop:scaleHeight t J<M.vol A)
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)(i0:Fin d)
 (P:Volume (V (K:=K) d) K)(hPA:P.valid (indicator A))(hOne:P.I (fun _=>1)=1)(hD:∀i,P.valid (indicator (net.D i)))
 (hHull:∀S,Reach A S→P.valid (indicator (Hull S)))
 (Pmark:Expectation X K)(embed:X→V (K:=K) d)(hEmbed:∀x,A (embed x))
 (Q:X→Fin N)(rep:Fin N→X)(hQ:∀i,Pmark.valid (fiberInd Q i))
 (hSigD:∀i x,net.D i (embed (rep (Q x)))↔net.D i (embed x))
 (hSigT:∀i k x,net.test i k (embed (rep (Q x)))↔net.test i k (embed x))
 (lam:K)(hLam:0≤lam)(hq:0<q)(rate:Fin m→K)(topRate:K)(ha:∀i,0≤rate i)(hRate:0≤topRate)
 (hTest:∀i k,rate i≤Pmark.E (indicator (fun x=>net.test i k (embed x)))*lam)
 (hTopRate:∀i,net.level i=J→topRate≤rate i)
 (Pgauss:TailIntegral K)
 (h:K→K)(hLip:∀x y,Bound (mag (y-x)) (h y-h x))
 (hk:∀w,0≤w→Pgauss.valid (kernel sup w))(htk:∀w,0≤w→Pgauss.valid (fun t=>t*kernel sup w t))
 (hl:∀w,0<w→Pgauss.valid (fun t=>t*linearKernel sup w t))(httk:Pgauss.valid (fun t=>t*t*rho sup t))
 (hhp:Pgauss.valid (fun t=>h t*rho sup t))(hhm:Pgauss.valid (fun t=>h (-t)*rho sup t))
 (Qgauss:TailPieces Pgauss (fun t=>(h t-normalMean sup Pgauss h)*rho sup t))
 (hv:∀x,Pgauss.valid (fun t=>(h (oriented x t)-normalMean sup Pgauss h)*kernel sup (mag x) t))
 (s0:K)(hs0:0<s0)
 (hVar:let p:=pushWeight Pmark Q
    let ins:=fun z i=>stateInsert z (embed (rep i))
    let G:=actualHullFunctional P A
    s0*s0≤markedSingle sup p ins (fun _=>False) lam (fun z=>G z*G z)-(markedSingle sup p ins (fun _=>False) lam G)*(markedSingle sup p ins (fun _=>False) lam G)):
 let p:=pushWeight Pmark Q
 let ins:=fun z i=>stateInsert z (embed (rep i))
 let G:=actualHullFunctional P A
 let μ:=markedSingle sup p ins (fun _=>False) lam G
 let var:=markedSingle sup p ins (fun _=>False) lam (fun z=>G z*G z)-μ*μ
 let σ:=posRoot sup 2 var
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 let a:=fun x=>capFirstBudget P net.D w wTop (embed x)
 let b:=fun x y=>capSecondBudget P net.D w wTop (embed x) (embed y)
 let Ap:=Pmark.E (fun x=>pPow sup d (a x))
 let row:=Pmark.E (fun y=>Pmark.E (fun x=>a x*b x y)*Pmark.E (fun x=>a x*b x y))
 let Sraw:=posRoot sup 2 (18*lam*row)
 var≤lam*Pmark.E (fun x=>a x*a x)∧
 Bound (lam*10*(s0⁻¹*s0⁻¹*Sraw+pPow sup d s0⁻¹*Ap))
 (markedSingle sup p ins (fun _=>False) lam (fun z=>h (σ⁻¹*(G z-μ)))-normalMean sup Pgauss h):=by
 dsimp
 let p:=pushWeight Pmark Q
 let marks:=fun i=>embed (rep i)
 let ins:=fun z i=>stateInsert z (marks i)
 let G:=actualHullFunctional P A
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 let a:=fun x=>capFirstBudget P net.D w wTop (embed x)
 let b:=fun x y=>capSecondBudget P net.D w wTop (embed x) (embed y)
 have hp:=push_weights_sum Pmark Q hQ
 have hp0:=push_weight_nonneg Pmark Q hQ
 have hTest':∀i k,rate i≤hitMass p marks (net.test i k)*lam:=by
   intro i k
   have h:=signature_hit_mass Pmark embed Q rep hQ (net.test i k) (hSigT i k)
   change hitMass p marks (net.test i k)=_ at h
   rw[h]
   exact hTest i k
 obtain ⟨ha',hb',hf1,hf2⟩:=actual_marked_hull_fourth_budgets sup M A hAv hA R C hR hC hBox F MF t ht htA hTop net i0 P hPA hOne hD hHull p marks hp hp0 (fun i=>hEmbed (rep i)) lam hLam hq rate topRate ha hRate hTest' hTopRate
 have hIns:∀S i j,ins (ins S i) j=ins (ins S j) i:=fun S i j=>state_insert_comm S (marks i) (marks j)
 have hG:=hull_functional_bounded P A hPA hA hHull
 obtain ⟨hAS,hBL,hBR⟩:=cap_budget_signature P net.D w wTop embed Q rep hSigD
 obtain ⟨hw,hwt,_,_⟩:=actual_scale_empty_weights sup net p marks hp hp0 lam hLam hq rate topRate ha hRate hTest' hTopRate
 obtain ⟨hA0,hB0⟩:=cap_budgets_nonnegative P net.D hD w wTop hw hwt
 have hAS':∀x,a (rep (Q x))=a x:=hAS
 have hE:=invariant_pushforward Pmark Q rep hQ (fun x=>a x*a x) (fun x=>by rw[hAS' x])
 constructor
 · have h:=marked_variance_upper_from_fourth sup p ins (fun _=>False) hp hp0 hIns lam hLam G hG (fun i=>a (rep i)) ha' hf1
   rw[hE.2]
   exact h
 · exact signature_normal_test_bound sup Pgauss h hLip hk htk hl httk hhp hhm Qgauss hv Pmark Q rep hQ ins (fun _=>False) hIns lam hLam G hG s0 hs0 hVar d a b
     (fun x=>hA0 (embed x)) (fun x y=>(hB0 (embed x) (embed y)).1) (fun x y=>(hB0 (embed x) (embed y)).2) hAS hBL hBR hf1 hf2
end R141SignatureHullNormal
#print axioms R141SignatureHullNormal.actual_signature_hull_normal_bound

