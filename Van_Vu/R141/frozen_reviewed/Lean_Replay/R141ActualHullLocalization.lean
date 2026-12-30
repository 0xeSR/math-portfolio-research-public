
import R141BodyVolumeVariance
import R141ScaleLocalization
import R141MarkedLocalizationFourth
namespace R141ActualHullLocalization
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonMarked R141PoissonCovariance R141MarkedEmptiness R141MarkedOccupancy R141QuantizedMarks R141CapSignatureQuantization R141CentroidOutline R141PolarGeometry R141UniformCapVarianceV2 R141CapNet R141HullVarianceLimit R141SimplexEvent R141ScaleExponential R141CapCutVolume R141ScaleLocalization R141CapSupport R141BodyVolumeVariance
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem missed_complement {d:Nat}(S:V (K:=K) d→Prop):
 missed (K:=K) S=(fun y=>1-indicator (Hull S) y):=by
 funext y
 classical
 by_cases h:Hull S y
 · unfold missed;rw[ind_eq_zero _ _ (by intro hn;exact hn h),ind_eq_one _ _ h];grind
 · unfold missed;rw[ind_eq_one (fun p=>¬Hull S p) y h,ind_eq_zero _ _ h];grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem body_missed_identity {d:Nat}(P:Volume (V (K:=K) d) K)(S:V (K:=K) d→Prop)
 (hHull:P.valid (indicator (Hull S)))(hOne:P.I (fun _=>1)=1):
 P.valid (missed S)∧Fvol P S=1-vol P (Hull S):=by
 rw[missed_complement]
 constructor
 · exact domain_sub P.toDomain _ _ (P.const 1) hHull
 · unfold Fvol;rw[missed_complement,I_sub P _ _ (P.const 1) hHull,hOne];rfl
theorem reachable_first_actual_localization (sup:SupExists (K:=K)){d m q J:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hA:Convex A)
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (t:K)(ht:0<t)(htA:t<M.vol A)(hTop:scaleHeight t J<M.vol A)
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)(i0:Fin d)
 (P:Volume (V (K:=K) d) K)(hOne:P.I (fun _=>1)=1)(hD:∀i,P.valid (indicator (net.D i)))
 (hHull:∀S,Reach A S→P.valid (indicator (Hull S)))
 (S:V (K:=K) d→Prop)(hS:Reach A S)(x:V (K:=K) d)(hx:A x):
 Bound (gated P net.D (fun i=>activeCap net S i∧net.D i x) (topEvent net S))
   (actualHullFunctional P A (stateInsert S x)-actualHullFunctional P A S):=by
 have hX:=reach_insert A S x hS hx
 have hG:=actualHullFunctional_eq P A S hS
 have hGx:=actualHullFunctional_eq P A (stateInsert S x) hX
 have hM:=body_missed_identity P S (hHull S hS) hOne
 have hMX:=body_missed_identity P (stateInsert S x) (hHull _ hX) hOne
 rw[hG,hGx]
 obtain ⟨n,xs,hEq,hXs⟩:=hS
 have hEq':S=TupleSet xs:=hEq
 have h:=actual_integrated_first_localization sup M A hAv hA R C hR hC hBox F MF t ht htA hTop net i0 xs hXs x hx P hD (by rw[←hEq'];exact hM.1) (by rw[←hEq'];exact hMX.1)
 rw[←hEq'] at h
 change Bound _ (Fvol P S-Fvol P (stateInsert S x)) at h
 rw[hM.2,hMX.2] at h
 have he:1-vol P (Hull S)-(1-vol P (Hull (stateInsert S x)))=vol P (Hull (stateInsert S x))-vol P (Hull S):=by grind
 rw[he] at h
 exact h
theorem reachable_second_actual_localization (sup:SupExists (K:=K)){d m q J:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hA:Convex A)
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (t:K)(ht:0<t)(htA:t<M.vol A)(hTop:scaleHeight t J<M.vol A)
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)(i0:Fin d)
 (P:Volume (V (K:=K) d) K)(hOne:P.I (fun _=>1)=1)(hD:∀i,P.valid (indicator (net.D i)))
 (hHull:∀S,Reach A S→P.valid (indicator (Hull S)))
 (S:V (K:=K) d→Prop)(hS:Reach A S)(x z:V (K:=K) d)(hx:A x)(hz:A z):
 Bound (gated P net.D (fun i=>activeCap net S i∧net.D i x∧net.D i z) (topEvent net S))
   (actualHullFunctional P A (stateInsert (stateInsert S x) z)-actualHullFunctional P A (stateInsert S x)-
    actualHullFunctional P A (stateInsert S z)+actualHullFunctional P A S):=by
 let X:=stateInsert S x
 let Z:=stateInsert S z
 let XZ:=stateInsert X z
 have hX:=reach_insert A S x hS hx
 have hZ:=reach_insert A S z hS hz
 have hXZ:=reach_insert A X z hX hz
 have hM:=body_missed_identity P S (hHull S hS) hOne
 have hMX:=body_missed_identity P X (hHull X hX) hOne
 have hMZ:=body_missed_identity P Z (hHull Z hZ) hOne
 have hMXZ:=body_missed_identity P XZ (hHull XZ hXZ) hOne
 rw[actualHullFunctional_eq P A XZ hXZ,actualHullFunctional_eq P A X hX,actualHullFunctional_eq P A Z hZ,actualHullFunctional_eq P A S hS]
 obtain ⟨n,xs,hEq,hXs⟩:=hS
 have hEq':S=TupleSet xs:=hEq
 have h:=actual_integrated_second_localization sup M A hAv hA R C hR hC hBox F MF t ht htA hTop net i0 xs hXs x z hx hz P hD
   (by rw[←hEq'];exact hM.1) (by rw[←hEq'];exact hMX.1) (by rw[←hEq'];exact hMZ.1) (by rw[←hEq'];exact hMXZ.1)
 rw[←hEq'] at h
 change Bound _ (Fvol P XZ-Fvol P X-Fvol P Z+Fvol P S) at h
 rw[hM.2,hMX.2,hMZ.2,hMXZ.2] at h
 have he:1-vol P (Hull XZ)-(1-vol P (Hull X))-(1-vol P (Hull Z))+(1-vol P (Hull S))=
   -(vol P (Hull XZ)-vol P (Hull X)-vol P (Hull Z)+vol P (Hull S)):=by grind
 rw[he] at h
 unfold Bound at *
 grind
end R141ActualHullLocalization
#print axioms R141ActualHullLocalization.reachable_first_actual_localization
#print axioms R141ActualHullLocalization.reachable_second_actual_localization

namespace R141ActualHullLocalization
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141AffineVarianceCells R141CapVarianceCells R141ReachableMarkBounds R141PoissonMarked R141PoissonCovariance R141MarkedEmptiness R141MarkedOccupancy R141QuantizedMarks R141CapSignatureQuantization R141CentroidOutline R141PolarGeometry R141UniformCapVarianceV2 R141CapNet R141HullVarianceLimit R141SimplexEvent R141ScaleExponential R141CapCutVolume R141ScaleLocalization R141CapSupport R141BodyVolumeVariance R141Stein R141LocalizationMoments
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem reachable_event_fourth {S:Type}{m n:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(hp:sumV p=1)(hp0:∀i,0≤p i)
 (ins:S→Fin m→S)(s:S)(R:S→Prop)(hR:∀z,R z→∀i,R (ins z i))(hs:R s)(L:K)(hL:0≤L)
 (E:Fin n→S→Prop)(c w:Fin n→K)(hc:∀i,0≤c i)(hw:∀i,0≤w i)
 (hProb:∀i,markedSingle sup p ins s L (indicator (E i))≤(w i*w i)*(w i*w i))
 (f:S→K)(hf:UniformlyBounded f)
 (hPoint:∀z,R z→Bound (sumV (fun i=>c i*indicator (E i) z)) (f z)):
 let P:=markedExpectation sup p ins s hp hp0 L hL
 let Q:=sumV (fun i=>c i*w i)
 fourth P f≤(Q*Q)*(Q*Q):=by
 dsimp
 let P:=markedExpectation sup p ins s hp hp0 L hL
 let g:S→K:=fun z=>sumV (fun i=>c i*indicator (E i) z)
 have hE:∀i,P.valid (indicator (E i)):=fun i=>indicator_ub _
 have hg:P.valid g:=finite_sum_valid P.toDomain _ (fun i=>P.scale _ _ (hE i))
 have hF:P.valid f:=hf
 have hBounds:∀z,R z→square (square f) z≤square (square g) z:=by
   intro z hz
   have h:=hPoint z hz
   have hg0:0≤g z:=nonneg_sum _ (fun i=>OrderedRing.mul_nonneg (hc i) (ind_pos _ _))
   have hSq:f z*f z≤g z*g z:=by
     by_cases hF0:0≤f z
     · have h1:=OrderedRing.mul_le_mul_of_nonneg_right h.2 hF0
       have h2:=OrderedRing.mul_le_mul_of_nonneg_left h.2 hg0
       grind
     · have hF1:0≤ -f z:=by grind
       have hF2:-f z≤g z:=by unfold Bound at h;grind
       have h1:=OrderedRing.mul_le_mul_of_nonneg_right hF2 hF1
       have h2:=OrderedRing.mul_le_mul_of_nonneg_left hF2 hg0
       grind
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right hSq (sq_nonneg (f z))
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left hSq (sq_nonneg (g z))
   unfold square sq at *
   grind
 have hFG:=marked_reachable_mono sup p hp hp0 ins R hR s hs L hL (square (square f)) (square (square g))
   (P.mul _ _ (P.mul _ _ hF hF) (P.mul _ _ hF hF)) (P.mul _ _ (P.mul _ _ hg hg) (P.mul _ _ hg hg)) hBounds
 change fourth P f≤fourth P g at hFG
 have hFour:=empty_event_envelope_fourth P E hE c w hc hw hProb g hg (fun _=>Std.le_refl _)
 exact Std.le_trans hFG hFour
end R141ActualHullLocalization
#print axioms R141ActualHullLocalization.reachable_event_fourth

namespace R141ActualHullLocalization
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141ReachableMarkBounds R141PoissonMarked R141MarkedEmptiness R141ScaleExponential R141ScaleLocalization R141CapSupport R141RealExponential R141MarkedLocalizationFourth
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem marked_event_union {S:Type}{m n:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(hp:sumV p=1)(hp0:∀i,0≤p i)
 (ins:S→Fin m→S)(s:S)(L:K)(hL:0≤L)(E:Fin n→S→Prop):
 markedSingle sup p ins s L (indicator (fun z=>∃i,E i z))≤sumV (fun i=>markedSingle sup p ins s L (indicator (E i))):=by
 let P:=markedExpectation sup p ins s hp hp0 L hL
 have hF:∀i,P.valid (indicator (E i)):=fun i=>indicator_ub _
 have hSum:=finite_sum_valid P.toDomain (fun i=>indicator (E i)) hF
 have hPt:∀z,indicator (K:=K) (fun z=>∃i,E i z) z≤sumV (fun i=>indicator (E i) z):=by
   intro z
   classical
   by_cases h:∃i,E i z
   · obtain ⟨i,hi⟩:=h
     rw[ind_eq_one _ _ ⟨i,hi⟩]
     have h:=sum_ge_term (fun j=>indicator (K:=K) (E j) z) (fun _=>ind_pos _ _) i
     rw[ind_eq_one _ _ hi] at h
     exact h
   · rw[ind_eq_zero (fun z=>∃i,E i z) z h]
     exact nonneg_sum _ (fun _=>ind_pos _ _)
 have h:=P.monotone _ _ (indicator_ub _) hSum hPt
 rw[expectation_finite_sum P _ hF] at h
 exact h
theorem actual_scale_empty_weights (sup:SupExists (K:=K)){d m q J N:Nat}{M:AffineVolumeModel d K}{A:V (K:=K) d→Prop}{t:K}
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)
 (p:Fin N→K)(marks:Fin N→V (K:=K) d)(hp:sumV p=1)(hp0:∀i,0≤p i)
 (L:K)(hL:0≤L)(hq:0<q)(rate:Fin m→K)(topRate:K)(ha:∀i,0≤rate i)(hTop:0≤topRate)
 (hTest:∀i k,rate i≤hitMass p marks (net.test i k)*L)
 (hTopRate:∀i,net.level i=J→topRate≤rate i):
 let ins:=fun z i=>stateInsert z (marks i)
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 (∀i,0≤w i)∧0≤wTop∧
 (∀i,markedSingle sup p ins (fun _=>False) L (indicator (fun S=>activeCap net S i))≤(w i*w i)*(w i*w i))∧
 markedSingle sup p ins (fun _=>False) L (indicator (topEvent net))≤(wTop*wTop)*(wTop*wTop):=by
 dsimp
 classical
 let ins:=fun z i=>stateInsert z (marks i)
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 have hqK:1≤(q:K):=by cases q with |zero=>omega |succ q=>have h:=nat_nonnegative (K:=K) q;grind
 have hmK:1≤((m+1:Nat):K):=by have h:=nat_nonnegative (K:=K) m;grind
 have hw:∀i,0≤w i:=by intro i;unfold w;split;grind;exact OrderedRing.mul_nonneg (by grind) (Std.le_of_lt (exp_positive sup _))
 have hmQ:1≤((m+1:Nat):K)*(q:K):=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hmK (show 0≤(q:K) by grind)
   grind
 refine ⟨hw,OrderedRing.mul_nonneg (by grind) (Std.le_of_lt (exp_positive sup _)),?_,?_⟩
 · intro i
   by_cases h:net.level i=0
   · have he:(fun S=>activeCap net S i)=(fun _:V (K:=K) d→Prop=>True):=by funext S;apply propext;unfold activeCap;grind
     rw[he,if_pos h]
     have hInd:indicator (K:=K) (fun _:V (K:=K) d→Prop=>True)=(fun _=>1):=by funext S;exact ind_eq_one _ _ True.intro
     rw[hInd,markedSingle_const sup p _ _ hp L hL]
     grind
   · have he:(fun S=>activeCap net S i)=(fun S=>∃k:Fin q,NoHit (net.test i k) S):=by
       funext S;apply propext;constructor
       · intro hA;rcases hA with he|he
         · exact False.elim (h he)
         · exact he
       · intro hE;exact Or.inr hE
     rw[he,if_neg h]
     exact Std.le_trans (marked_test_union_empty_bound sup p marks hp hp0 L hL (net.test i) (rate i) (ha i) (hTest i)) (exp_quarter_weight sup (q:K) hqK (rate i))
 · let E:Fin m→(V (K:=K) d→Prop)→Prop:=fun i S=>net.level i=J∧∃k:Fin q,NoHit (net.test i k) S
   have he:topEvent net=(fun S=>∃i,E i S):=rfl
   rw[he]
   have hUnion:=marked_event_union sup p hp hp0 ins (fun _=>False) L hL E
   have hR:∀i,markedSingle sup p ins (fun _=>False) L (indicator (E i))≤(q:K)*expReal sup (-topRate):=by
     intro i
     by_cases h:net.level i=J
     · have he:E i=(fun S=>∃k:Fin q,NoHit (net.test i k) S):=by funext S;apply propext;unfold E;grind
       rw[he]
       exact marked_test_union_empty_bound sup p marks hp hp0 L hL (net.test i) topRate hTop (fun k=>Std.le_trans (hTopRate i h) (hTest i k))
     · have he:E i=(fun _=>False):=by funext S;apply propext;unfold E;grind
       rw[he]
       have hInd:indicator (K:=K) (fun _:V (K:=K) d→Prop=>False)=(fun _=>0):=by funext S;exact ind_eq_zero _ _ (fun h=>h)
       rw[hInd,markedSingle_const sup p _ _ hp L hL]
       exact OrderedRing.mul_nonneg (by grind) (Std.le_of_lt (exp_positive sup _))
   have hS:=R141Packing.sum_le (fun i=>markedSingle sup p ins (fun _=>False) L (indicator (E i))) (fun _=>(q:K)*expReal sup (-topRate)) hR
   rw[sum_const] at hS
   have hL0:0≤(q:K)*expReal sup (-topRate):=OrderedRing.mul_nonneg (by grind) (Std.le_of_lt (exp_positive sup _))
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show (m:K)≤((m+1:Nat):K) by grind) hL0
   have h2:=exp_quarter_weight sup (((m+1:Nat):K)*(q:K)) hmQ topRate
   have h3:((m+1:Nat):K)*((q:K)*expReal sup (-topRate))=((m+1:Nat):K)*(q:K)*expReal sup (-topRate):=by grind
   rw[h3] at h1
   exact Std.le_trans hUnion (Std.le_trans hS (Std.le_trans h1 h2))
end R141ActualHullLocalization
#print axioms R141ActualHullLocalization.actual_scale_empty_weights

namespace R141ActualHullLocalization
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141ReachableMarkBounds R141PoissonMarked R141MarkedEmptiness R141ScaleExponential R141ScaleLocalization R141CapSupport R141RealExponential R141MarkedLocalizationFourth R141Stein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem gated_event_coefficients {X S:Type}{m:Nat}(P:Volume X K)(D:Fin m→X→Prop)
 (active:Fin m→S→Prop)(top:S→Prop)(B:Fin m→Prop)(s:S)(hOne:P.I (fun _=>1)=1):
 gated P D (fun i=>active i s∧B i) (top s)=
 sumV (fun i:Fin (m+1)=>(Fin.lastCases (1:K) (fun i=>vol P (D i)*indicator (fun _:Unit=>B i) ()) i)*
    indicator (Fin.lastCases top active i) s):=by
 unfold gated
 rw[hOne]
 change indicator (fun _:Unit=>top s) ()*1+sumV (fun i=>indicator (fun _:Unit=>active i s∧B i) ()*vol P (D i))=
  sumV (fun i:Fin m=>(Fin.lastCases (1:K) (fun j=>vol P (D j)*indicator (fun _:Unit=>B j) ()) i.castSucc)*
    indicator (Fin.lastCases top active i.castSucc) s)+(Fin.lastCases (1:K) (fun j=>vol P (D j)*indicator (fun _:Unit=>B j) ()) (Fin.last m))*
    indicator (Fin.lastCases top active (Fin.last m)) s
 simp only[Fin.lastCases_castSucc,Fin.lastCases_last]
 have he:(fun i=>indicator (K:=K) (fun _:Unit=>active i s∧B i) ()*vol P (D i))=
   (fun i=>vol P (D i)*indicator (fun _:Unit=>B i) ()*indicator (active i) s):=by
   funext i
   classical
   by_cases ha:active i s <;> by_cases hb:B i
   · rw[ind_eq_one _ _ ⟨ha,hb⟩,ind_eq_one (fun _:Unit=>B i) () hb,ind_eq_one _ _ ha];grind
   · rw[ind_eq_zero _ _ (fun h=>hb h.2),ind_eq_zero (fun _:Unit=>B i) () hb,ind_eq_one _ _ ha];grind
   · rw[ind_eq_zero _ _ (fun h=>ha h.1),ind_eq_one (fun _:Unit=>B i) () hb,ind_eq_zero _ _ ha];grind
   · rw[ind_eq_zero _ _ (fun h=>ha h.1),ind_eq_zero (fun _:Unit=>B i) () hb,ind_eq_zero _ _ ha];grind
 rw[he]
 have hT:indicator (K:=K) (fun _:Unit=>top s) ()=indicator top s:=by
   classical
   by_cases h:top s
   · rw[ind_eq_one (fun _:Unit=>top s) () h,ind_eq_one top s h]
   · rw[ind_eq_zero (fun _:Unit=>top s) () h,ind_eq_zero _ _ h]
 rw[hT]
 grind
theorem reachable_gated_fourth {X S:Type}{m N:Nat}(sup:SupExists (K:=K))(P:Volume X K)(D:Fin m→X→Prop)
 (hD:∀i,P.valid (indicator (D i)))(hOne:P.I (fun _=>1)=1)
 (p:Fin N→K)(hp:sumV p=1)(hp0:∀i,0≤p i)(ins:S→Fin N→S)(s:S)
 (R:S→Prop)(hR:∀z,R z→∀i,R (ins z i))(hs:R s)(lam:K)(hLam:0≤lam)
 (active:Fin m→S→Prop)(top:S→Prop)(B:Fin m→Prop)
 (w:Fin m→K)(wTop:K)(hw:∀i,0≤w i)(hwt:0≤wTop)
 (hProb:∀i,markedSingle sup p ins s lam (indicator (active i))≤(w i*w i)*(w i*w i))
 (hTop:markedSingle sup p ins s lam (indicator top)≤(wTop*wTop)*(wTop*wTop))
 (f:S→K)(hf:UniformlyBounded f)(hPoint:∀z,R z→Bound (gated P D (fun i=>active i z∧B i) (top z)) (f z)):
 let E:=wTop+sumV (fun i=>vol P (D i)*indicator (fun _:Unit=>B i) ()*w i)
 fourth (markedExpectation sup p ins s hp hp0 lam hLam) f≤(E*E)*(E*E):=by
 dsimp
 let c:Fin (m+1)→K:=Fin.lastCases 1 (fun i=>vol P (D i)*indicator (fun _:Unit=>B i) ())
 let a:Fin (m+1)→S→Prop:=Fin.lastCases top active
 let w':Fin (m+1)→K:=Fin.lastCases wTop w
 have hc:∀i,0≤c i:=by
   intro i;refine Fin.lastCases ?_ (fun j=>?_) i
   · unfold c;rw[Fin.lastCases_last];grind
   · unfold c;rw[Fin.lastCases_castSucc];exact OrderedRing.mul_nonneg (vol_nonneg P _ (hD j)) (ind_pos _ _)
 have hw':∀i,0≤w' i:=by
   intro i;refine Fin.lastCases ?_ (fun j=>?_) i
   · unfold w';rw[Fin.lastCases_last];exact hwt
   · unfold w';rw[Fin.lastCases_castSucc];exact hw j
 have hPr:∀i,markedSingle sup p ins s lam (indicator (a i))≤(w' i*w' i)*(w' i*w' i):=by
   intro i;refine Fin.lastCases ?_ (fun j=>?_) i
   · unfold a w';rw[Fin.lastCases_last,Fin.lastCases_last];exact hTop
   · unfold a w';rw[Fin.lastCases_castSucc,Fin.lastCases_castSucc];exact hProb j
 have hPt:∀z,R z→Bound (sumV (fun i=>c i*indicator (a i) z)) (f z):=by
   intro z hz
   have h:=hPoint z hz
   rw[gated_event_coefficients P D active top B z hOne] at h
   exact h
 have h:=reachable_event_fourth sup p hp hp0 ins s R hR hs lam hLam a c w' hc hw' hPr f hf hPt
 dsimp at h
 have he:sumV (fun i=>c i*w' i)=wTop+sumV (fun i=>vol P (D i)*indicator (fun _:Unit=>B i) ()*w i):=by
   change sumV (fun i:Fin m=>c i.castSucc*w' i.castSucc)+c (Fin.last m)*w' (Fin.last m)=_
   unfold c w'
   simp only[Fin.lastCases_castSucc,Fin.lastCases_last]
   grind
 rw[he] at h
 exact h
end R141ActualHullLocalization
#print axioms R141ActualHullLocalization.reachable_gated_fourth

namespace R141ActualHullLocalization
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141ReachableMarkBounds R141PoissonMarked R141MarkedEmptiness R141ScaleExponential R141ScaleLocalization R141CapCutVolume R141CapSupport R141RealExponential R141MarkedLocalizationFourth R141Stein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def capFirstBudget {X:Type}{m:Nat}(P:Volume X K)(D:Fin m→X→Prop)(w:Fin m→K)(top:K)(x:X):K:=
 top+sumV (fun i=>vol P (D i)*indicator (D i) x*w i)
noncomputable def capSecondBudget {X:Type}{m:Nat}(P:Volume X K)(D:Fin m→X→Prop)(w:Fin m→K)(top:K)(x z:X):K:=
 top+sumV (fun i=>vol P (D i)*indicator (D i) x*indicator (D i) z*w i)
theorem cap_budgets_nonnegative {X:Type}{m:Nat}(P:Volume X K)(D:Fin m→X→Prop)(hD:∀i,P.valid (indicator (D i)))
 (w:Fin m→K)(top:K)(hw:∀i,0≤w i)(hTop:0≤top):
 (∀x,0≤capFirstBudget P D w top x)∧(∀x z,0≤capSecondBudget P D w top x z∧capSecondBudget P D w top x z≤capFirstBudget P D w top x):=by
 constructor
 · intro x
   unfold capFirstBudget
   have h:=nonneg_sum (fun i=>vol P (D i)*indicator (D i) x*w i)
     (fun i=>OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (vol_nonneg P _ (hD i)) (ind_pos _ _)) (hw i))
   grind
 · intro x z
   unfold capSecondBudget capFirstBudget
   have h:=nonneg_sum (fun i=>vol P (D i)*indicator (D i) x*indicator (D i) z*w i)
     (fun i=>OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (vol_nonneg P _ (hD i)) (ind_pos _ _)) (ind_pos _ _)) (hw i))
   have hPt:∀i,vol P (D i)*indicator (D i) x*indicator (D i) z*w i≤vol P (D i)*indicator (D i) x*w i:=by
     intro i
     classical
     by_cases hz:D i z
     · rw[ind_eq_one _ _ hz];grind
     · rw[ind_eq_zero _ _ hz]
       have h:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (vol_nonneg P _ (hD i)) (ind_pos (D i) x)) (hw i)
       grind
   have hS:=R141Packing.sum_le _ _ hPt
   grind
theorem actual_marked_hull_fourth_budgets (sup:SupExists (K:=K)){d m q J N:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hA:Convex A)
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (t:K)(ht:0<t)(htA:t<M.vol A)(hTop:scaleHeight t J<M.vol A)
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)(i0:Fin d)
 (P:Volume (V (K:=K) d) K)(hPA:P.valid (indicator A))(hOne:P.I (fun _=>1)=1)(hD:∀i,P.valid (indicator (net.D i)))
 (hHull:∀S,Reach A S→P.valid (indicator (Hull S)))
 (p:Fin N→K)(marks:Fin N→V (K:=K) d)(hp:sumV p=1)(hp0:∀i,0≤p i)(hMarks:∀i,A (marks i))
 (lam:K)(hLam:0≤lam)(hq:0<q)(rate:Fin m→K)(topRate:K)(ha:∀i,0≤rate i)(hRate:0≤topRate)
 (hTest:∀i k,rate i≤hitMass p marks (net.test i k)*lam)
 (hTopRate:∀i,net.level i=J→topRate≤rate i):
 let ins:=fun z i=>stateInsert z (marks i)
 let G:=actualHullFunctional P A
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 let a:=fun i=>capFirstBudget P net.D w wTop (marks i)
 let b:=fun i j=>capSecondBudget P net.D w wTop (marks i) (marks j)
 let Pcnt:=markedExpectation sup p ins (fun _=>False) hp hp0 lam hLam
 (∀i,0≤a i)∧(∀i j,0≤b i j∧b i j≤a i)∧
 (∀i,fourth Pcnt (addOne ins G i)≤(a i*a i)*(a i*a i))∧
 (∀i j,fourth Pcnt (secondAdd ins G i j)≤(b i j*b i j)*(b i j*b i j)):=by
 dsimp
 let ins:=fun z i=>stateInsert z (marks i)
 let G:=actualHullFunctional P A
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 obtain ⟨hw,hwt,hProb,hTopProb⟩:=actual_scale_empty_weights sup net p marks hp hp0 lam hLam hq rate topRate ha hRate hTest hTopRate
 have hB:=cap_budgets_nonnegative P net.D hD w wTop hw hwt
 have hG:=hull_functional_bounded P A hPA hA hHull
 have hGI:∀i,UniformlyBounded (fun z=>G (ins z i)):=by
   intro i;obtain ⟨B,hB,hGb⟩:=hG;exact ⟨B,hB,fun z=>hGb _⟩
 have hD1:∀i,UniformlyBounded (addOne ins G i):=by
   intro i
   obtain ⟨B,hB,hGb⟩:=hG
   refine ⟨B+B,by grind,fun z=>?_⟩
   unfold addOne
   exact bound_sub _ _ _ _ (hGb _) (hGb _)
 have hD2:∀i j,UniformlyBounded (secondAdd ins G i j):=by
   intro i j
   obtain ⟨B,hB,hGb⟩:=hD1 i
   refine ⟨B+B,by grind,fun z=>?_⟩
   unfold secondAdd addOne
   exact bound_sub _ _ _ _ (hGb _) (hGb _)
 have hReach:∀S,Reach A S→∀i,Reach A (ins S i):=fun S hS i=>reach_insert A S (marks i) hS (hMarks i)
 refine ⟨fun i=>hB.1 _,fun i j=>hB.2 _ _,?_,?_⟩
 · intro i
   have h:=reachable_gated_fourth sup P net.D hD hOne p hp hp0 ins (fun _=>False) (Reach A) hReach (reach_empty A) lam hLam
     (fun j S=>activeCap net S j) (topEvent net) (fun j=>net.D j (marks i)) w wTop hw hwt hProb hTopProb
     (addOne ins G i) (hD1 i)
     (fun S hS=>reachable_first_actual_localization sup M A hAv hA R C hR hC hBox F MF t ht htA hTop net i0 P hOne hD hHull S hS (marks i) (hMarks i))
   dsimp at h
   have he:(fun j=>vol P (net.D j)*indicator (K:=K) (fun _:Unit=>net.D j (marks i)) ()*w j)=
      (fun j=>vol P (net.D j)*indicator (net.D j) (marks i)*w j):=by
     funext j
     classical
     by_cases hj:net.D j (marks i)
     · rw[ind_eq_one (fun _:Unit=>net.D j (marks i)) () hj,ind_eq_one _ _ hj]
     · rw[ind_eq_zero (fun _:Unit=>net.D j (marks i)) () hj,ind_eq_zero _ _ hj]
   rw[he] at h
   exact h
 · intro i j
   have hPoint:∀S,Reach A S→Bound (gated P net.D (fun k=>activeCap net S k∧(net.D k (marks i)∧net.D k (marks j))) (topEvent net S)) (secondAdd ins G i j S):=by
     intro S hS
     have h:=reachable_second_actual_localization sup M A hAv hA R C hR hC hBox F MF t ht htA hTop net i0 P hOne hD hHull S hS (marks i) (marks j) (hMarks i) (hMarks j)
     have he:(fun k=>activeCap net S k∧net.D k (marks i)∧net.D k (marks j))=(fun k=>activeCap net S k∧(net.D k (marks i)∧net.D k (marks j))):=rfl
     rw[he] at h
     unfold secondAdd addOne
     have he:ins (ins S i) j=ins (ins S j) i:=state_insert_comm S (marks i) (marks j)
     change Bound _ (G (ins (ins S i) j)-G (ins S i)-G (ins S j)+G S) at h
     rw[he] at h
     have ee:G (ins (ins S j) i)-G (ins S j)-(G (ins S i)-G S)=G (ins (ins S j) i)-G (ins S i)-G (ins S j)+G S:=by grind
     rw[ee]
     exact h
   have h:=reachable_gated_fourth sup P net.D hD hOne p hp hp0 ins (fun _=>False) (Reach A) hReach (reach_empty A) lam hLam
     (fun k S=>activeCap net S k) (topEvent net) (fun k=>net.D k (marks i)∧net.D k (marks j)) w wTop hw hwt hProb hTopProb
     (secondAdd ins G i j) (hD2 i j) hPoint
   dsimp at h
   have he:(fun k=>vol P (net.D k)*indicator (K:=K) (fun _:Unit=>net.D k (marks i)∧net.D k (marks j)) ()*w k)=
      (fun k=>vol P (net.D k)*indicator (net.D k) (marks i)*indicator (net.D k) (marks j)*w k):=by
     funext k
     classical
     by_cases hi:net.D k (marks i) <;> by_cases hj:net.D k (marks j)
     · rw[ind_eq_one (fun _:Unit=>net.D k (marks i)∧net.D k (marks j)) () ⟨hi,hj⟩,ind_eq_one _ _ hi,ind_eq_one _ _ hj];grind
     · rw[ind_eq_zero (fun _:Unit=>net.D k (marks i)∧net.D k (marks j)) () (fun h=>hj h.2),ind_eq_one _ _ hi,ind_eq_zero _ _ hj];grind
     · rw[ind_eq_zero (fun _:Unit=>net.D k (marks i)∧net.D k (marks j)) () (fun h=>hi h.1),ind_eq_zero _ _ hi,ind_eq_one _ _ hj];grind
     · rw[ind_eq_zero (fun _:Unit=>net.D k (marks i)∧net.D k (marks j)) () (fun h=>hi h.1),ind_eq_zero _ _ hi,ind_eq_zero _ _ hj];grind
   rw[he] at h
   exact h
end R141ActualHullLocalization
#print axioms R141ActualHullLocalization.actual_marked_hull_fourth_budgets

