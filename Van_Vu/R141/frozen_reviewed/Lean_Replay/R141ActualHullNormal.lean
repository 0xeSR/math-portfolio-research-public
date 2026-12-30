
import R141ActualHullLocalization
import R141FiniteMarkedGaussianNormal
import R141RationalMultiplicityMoments
namespace R141ActualHullNormal
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141ReachableMarkBounds R141PoissonMarked R141MarkedEmptiness R141ScaleExponential R141ScaleLocalization R141CapCutVolume R141CapSupport R141RealExponential R141MarkedLocalizationFourth R141Stein R141ActualHullLocalization R141RationalMoments R141PositiveRoots R141Standardize R141Wasserstein R141GaussianSteinSolution R141GaussianIntegral R141ScalarStein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem fourth_scale_eq {S:Type}(P:Expectation S K)(f:S→K)(hf:P.valid f)(a:K):
 fourth P (fun z=>a*f z)=(a*a)*(a*a)*fourth P f:=by
 unfold fourth second square
 have he:(fun z=>((a*f z)*(a*f z))*((a*f z)*(a*f z)))=(fun z=>(a*a)*(a*a)*((f z*f z)*(f z*f z))):=by funext z;grind
 rw[he,P.linear_scale _ _ (P.mul _ _ (P.mul _ _ hf hf) (P.mul _ _ hf hf))]
theorem marked_variance_upper_from_fourth {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L:K)(hL:0≤L)(G:S→K)(hG:UniformlyBounded G)(a:Fin m→K)(ha:∀i,0≤a i)
 (hAf:∀i,fourth (markedExpectation sup p ins s hp hp0 L hL) (addOne ins G i)≤(a i*a i)*(a i*a i)):
 markedSingle sup p ins s L (fun z=>G z*G z)-(markedSingle sup p ins s L G)*(markedSingle sup p ins s L G)≤L*sumV (fun i=>p i*(a i*a i)):=by
 let P:=markedExpectation sup p ins s hp hp0 L hL
 obtain ⟨M,hM,hGb⟩:=hG
 have hD:∀i,P.valid (addOne ins G i):=by
   intro i;refine ⟨M+M,by grind,fun z=>?_⟩
   exact bound_sub _ _ _ _ (hGb _) (hGb _)
 have hSecond:∀i,second P (addOne ins G i)≤a i*a i:=fun i=>second_from_fourth P _ (hD i) _ (ha i) (hAf i)
 have hEF:∀i,P.valid (fun z=>p i*square (addOne ins G i) z):=fun i=>P.scale _ _ (P.mul _ _ (hD i) (hD i))
 have hEq:markEnergy p ins G=(fun z=>sumV (fun i=>p i*square (addOne ins G i) z)):=rfl
 have h1:=finite_marked_poisson_poincare sup p ins s hp hp0 hIns L M hL hM G hGb
 rw[hEq] at h1
 change _≤L*P.E (fun z=>sumV (fun i=>p i*square (addOne ins G i) z)) at h1
 rw[expectation_finite_sum P _ hEF] at h1
 have he:(fun i=>P.E (fun z=>p i*square (addOne ins G i) z))=(fun i=>p i*second P (addOne ins G i)):=by
   funext i;unfold second square;rw[P.linear_scale _ _ (P.mul _ _ (hD i) (hD i))]
 rw[he] at h1
 have h2:=R141Packing.sum_le _ _ (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (hSecond i) (hp0 i))
 exact Std.le_trans h1 (OrderedRing.mul_le_mul_of_nonneg_left h2 hL)
theorem normalized_marked_gaussian_test (sup:SupExists (K:=K)){S:Type}{m:Nat}(Pgauss:TailIntegral K)
 (h:K→K)(hLip:∀x y,Bound (mag (y-x)) (h y-h x))
 (hk:∀w,0≤w→Pgauss.valid (kernel sup w))(htk:∀w,0≤w→Pgauss.valid (fun t=>t*kernel sup w t))
 (hl:∀w,0<w→Pgauss.valid (fun t=>t*linearKernel sup w t))(httk:Pgauss.valid (fun t=>t*t*rho sup t))
 (hhp:Pgauss.valid (fun t=>h t*rho sup t))(hhm:Pgauss.valid (fun t=>h (-t)*rho sup t))
 (Q:TailPieces Pgauss (fun t=>(h t-normalMean sup Pgauss h)*rho sup t))
 (hv:∀x,Pgauss.valid (fun t=>(h (oriented x t)-normalMean sup Pgauss h)*kernel sup (mag x) t))
 (p:Fin m→K)(ins:S→Fin m→S)(s:S)(hp:sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L:K)(hL:0≤L)(G:S→K)(hG:UniformlyBounded G)(σ:K)(hσ:0<σ)
 (hVar:markedSingle sup p ins s L (fun z=>G z*G z)-(markedSingle sup p ins s L G)*(markedSingle sup p ins s L G)=σ*σ)
 (a:Fin m→K)(b:Fin m→Fin m→K)(ha:∀i,0≤a i)(hb:∀i j,0≤b i j)
 (hAf:∀i,fourth (markedExpectation sup p ins s hp hp0 L hL) (addOne ins G i)≤(a i*a i)*(a i*a i))
 (hBf:∀i j,fourth (markedExpectation sup p ins s hp hp0 L hL) (secondAdd ins G i j)≤(b i j*b i j)*(b i j*b i j))
 (d:Nat)(Sraw:K)(hSraw:0≤Sraw)
 (hBudget:2*L*sumV (fun j=>p j*(secondOrderBudget p a b j*secondOrderBudget p a b j))≤Sraw*Sraw):
 let Gstd:=fun z=>σ⁻¹*(G z-markedSingle sup p ins s L G)
 Bound (L*10*(σ⁻¹*σ⁻¹*Sraw+sumV (fun i=>p i*pPow sup d (σ⁻¹*a i))))
   (markedSingle sup p ins s L (fun z=>h (Gstd z))-normalMean sup Pgauss h):=by
 dsimp
 let Pc:=markedExpectation sup p ins s hp hp0 L hL
 let Gstd:=fun z=>σ⁻¹*(G z-Pc.E G)
 let A:=fun i=>σ⁻¹*a i
 let B:=fun i j=>σ⁻¹*b i j
 let Pow:=fun i=>pPow sup d (A i)
 let S0:=σ⁻¹*σ⁻¹*Sraw
 have hGi:Pc.valid G:=hG
 have hσi:0<σ⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hσ
 have hσ1:σ*σ⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hStd:Pc.valid Gstd:=Pc.scale _ _ (center_valid Pc G hGi)
 have hMean:markedSingle sup p ins s L Gstd=0:=by
   change Pc.E Gstd=0
   change Pc.E (fun z=>σ⁻¹*centered Pc G z)=0
   rw[Pc.linear_scale _ _ (center_valid Pc G hGi)]
   unfold centered
   rw[E_sub Pc G _ hGi (Pc.const _),E_const Pc]
   grind
 have hSec:markedSingle sup p ins s L (fun z=>Gstd z*Gstd z)=1:=by
   change second Pc Gstd=1
   have hVar':sdSq Pc G=σ*σ:=by rw[center_second Pc G hGi];exact hVar
   change second Pc (fun z=>σ⁻¹*centered Pc G z)=1
   rw[second_scale Pc _ (center_valid Pc G hGi)]
   change σ⁻¹*σ⁻¹*sdSq Pc G=1
   rw[hVar']
   grind
 have hA:∀i,0≤A i:=fun i=>OrderedRing.mul_nonneg (by grind) (ha i)
 have hB:∀i j,0≤B i j:=fun i j=>OrderedRing.mul_nonneg (by grind) (hb i j)
 have hD:∀i,Pc.valid (addOne ins G i):=by
   intro i;obtain ⟨M,hM,hGb⟩:=hG;exact ⟨M+M,by grind,fun z=>bound_sub _ _ _ _ (hGb _) (hGb _)⟩
 have hD2:∀i j,Pc.valid (secondAdd ins G i j):=by
   intro i j;obtain ⟨M,hM,hGb⟩:=hD i;exact ⟨M+M,by grind,fun z=>bound_sub _ _ _ _ (hGb _) (hGb _)⟩
 have hAf':∀i,fourth Pc (addOne ins Gstd i)≤(A i*A i)*(A i*A i):=by
   intro i
   have he:addOne ins Gstd i=(fun z=>σ⁻¹*addOne ins G i z):=by funext z;unfold addOne Gstd;grind
   rw[he,fourth_scale_eq Pc _ (hD i)]
   have hh:=OrderedRing.mul_le_mul_of_nonneg_left (hAf i) (sq_nonneg (σ⁻¹*σ⁻¹))
   unfold sq at hh
   have he:(σ⁻¹*σ⁻¹)*(σ⁻¹*σ⁻¹)*((a i*a i)*(a i*a i))=(A i*A i)*(A i*A i):=by unfold A;grind
   rw[he] at hh
   exact hh
 have hBf':∀i j,fourth Pc (secondAdd ins Gstd i j)≤(B i j*B i j)*(B i j*B i j):=by
   intro i j
   have he:secondAdd ins Gstd i j=(fun z=>σ⁻¹*secondAdd ins G i j z):=by funext z;unfold secondAdd addOne Gstd;grind
   rw[he,fourth_scale_eq Pc _ (hD2 i j)]
   have hh:=OrderedRing.mul_le_mul_of_nonneg_left (hBf i j) (sq_nonneg (σ⁻¹*σ⁻¹))
   unfold sq at hh
   have he:(σ⁻¹*σ⁻¹)*(σ⁻¹*σ⁻¹)*((b i j*b i j)*(b i j*b i j))=(B i j*B i j)*(B i j*B i j):=by unfold B;grind
   rw[he] at hh
   exact hh
 have hP:∀i,(A i≤1→A i*A i*A i≤Pow i)∧(1≤A i→A i*A i≤Pow i):=fun i=>pPow_min23 sup d (A i) (hA i)
 have hS0:0≤S0:=OrderedRing.mul_nonneg (sq_nonneg σ⁻¹) hSraw
 have hRow:∀j,secondOrderBudget p A B j=σ⁻¹*σ⁻¹*secondOrderBudget p a b j:=by
   intro j;unfold secondOrderBudget A B
   rw[←sumV_scale]
   congr 1;funext i;grind
 have hBudget':2*L*sumV (fun j=>p j*(secondOrderBudget p A B j*secondOrderBudget p A B j))≤S0*S0:=by
   have he:(fun j=>p j*(secondOrderBudget p A B j*secondOrderBudget p A B j))=
     (fun j=>(σ⁻¹*σ⁻¹)*(σ⁻¹*σ⁻¹)*(p j*(secondOrderBudget p a b j*secondOrderBudget p a b j))):=by funext j;rw[hRow];grind
   rw[he,sumV_scale]
   have h:=OrderedRing.mul_le_mul_of_nonneg_left hBudget (sq_nonneg (σ⁻¹*σ⁻¹))
   unfold sq S0 at *
   grind
 exact finite_marked_gaussian_normal_test sup Pgauss h hLip hk htk hl httk hhp hhm Q hv p ins s hp hp0 hIns L S0 hL hS0 Gstd hStd hMean hSec A Pow B hA hB hAf' hBf' hP hBudget'
end R141ActualHullNormal
#print axioms R141ActualHullNormal.marked_variance_upper_from_fourth
#print axioms R141ActualHullNormal.normalized_marked_gaussian_test

namespace R141ActualHullNormal
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141ReachableMarkBounds R141PoissonMarked R141MarkedEmptiness R141ScaleExponential R141ScaleLocalization R141CapCutVolume R141CapSupport R141RealExponential R141MarkedLocalizationFourth R141Stein R141ActualHullLocalization R141RationalMoments R141PositiveRoots R141Standardize R141Wasserstein R141GaussianSteinSolution R141GaussianIntegral R141ScalarStein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem root_two_square (sup:SupExists (K:=K))(x:K)(hx:0≤x):
 0≤posRoot sup 2 x∧posRoot sup 2 x*posRoot sup 2 x=x:=by
 by_cases h:x=0
 · rw[h,root_zero];grind
 · have hP:=root_spec sup 2 (by omega) x (by grind)
   refine ⟨Std.le_of_lt hP.1,?_⟩
   have h:=hP.2
   simp only[power] at h
   grind
theorem actual_marked_hull_normal_test (sup:SupExists (K:=K)){d m q J N:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hA:Convex A)
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (t:K)(ht:0<t)(htA:t<M.vol A)(hTop:scaleHeight t J<M.vol A)
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)(i0:Fin d)
 (P:Volume (V (K:=K) d) K)(hPA:P.valid (indicator A))(hOne:P.I (fun _=>1)=1)(hD:∀i,P.valid (indicator (net.D i)))
 (hHull:∀S,Reach A S→P.valid (indicator (Hull S)))
 (p:Fin N→K)(marks:Fin N→V (K:=K) d)(hp:sumV p=1)(hp0:∀i,0≤p i)(hMarks:∀i,A (marks i))
 (lam:K)(hLam:0≤lam)(hq:0<q)(rate:Fin m→K)(topRate:K)(ha:∀i,0≤rate i)(hRate:0≤topRate)
 (hTest:∀i k,rate i≤hitMass p marks (net.test i k)*lam)
 (hTopRate:∀i,net.level i=J→topRate≤rate i)
 (Pgauss:TailIntegral K)
 (h:K→K)(hLip:∀x y,Bound (mag (y-x)) (h y-h x))
 (hk:∀w,0≤w→Pgauss.valid (kernel sup w))(htk:∀w,0≤w→Pgauss.valid (fun t=>t*kernel sup w t))
 (hl:∀w,0<w→Pgauss.valid (fun t=>t*linearKernel sup w t))(httk:Pgauss.valid (fun t=>t*t*rho sup t))
 (hhp:Pgauss.valid (fun t=>h t*rho sup t))(hhm:Pgauss.valid (fun t=>h (-t)*rho sup t))
 (Q:TailPieces Pgauss (fun t=>(h t-normalMean sup Pgauss h)*rho sup t))
 (hv:∀x,Pgauss.valid (fun t=>(h (oriented x t)-normalMean sup Pgauss h)*kernel sup (mag x) t))
 (hVar:let ins:=fun z i=>stateInsert z (marks i)
    let G:=actualHullFunctional P A
    0<markedSingle sup p ins (fun _=>False) lam (fun z=>G z*G z)-(markedSingle sup p ins (fun _=>False) lam G)*(markedSingle sup p ins (fun _=>False) lam G)):
 let ins:=fun z i=>stateInsert z (marks i)
 let G:=actualHullFunctional P A
 let μ:=markedSingle sup p ins (fun _=>False) lam G
 let var:=markedSingle sup p ins (fun _=>False) lam (fun z=>G z*G z)-μ*μ
 let σ:=posRoot sup 2 var
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 let a:=fun i=>capFirstBudget P net.D w wTop (marks i)
 let b:=fun i j=>capSecondBudget P net.D w wTop (marks i) (marks j)
 let Sraw:=posRoot sup 2 (2*lam*sumV (fun j=>p j*(secondOrderBudget p a b j*secondOrderBudget p a b j)))
 var≤lam*sumV (fun i=>p i*(a i*a i))∧
 Bound (lam*10*(σ⁻¹*σ⁻¹*Sraw+sumV (fun i=>p i*pPow sup d (σ⁻¹*a i))))
 (markedSingle sup p ins (fun _=>False) lam (fun z=>h (σ⁻¹*(G z-μ)))-normalMean sup Pgauss h):=by
 dsimp
 let ins:=fun z i=>stateInsert z (marks i)
 let G:=actualHullFunctional P A
 let μ:=markedSingle sup p ins (fun _=>False) lam G
 let var:=markedSingle sup p ins (fun _=>False) lam (fun z=>G z*G z)-μ*μ
 let σ:=posRoot sup 2 var
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 let a:=fun i=>capFirstBudget P net.D w wTop (marks i)
 let b:=fun i j=>capSecondBudget P net.D w wTop (marks i) (marks j)
 let raw:=2*lam*sumV (fun j=>p j*(secondOrderBudget p a b j*secondOrderBudget p a b j))
 let Sraw:=posRoot sup 2 raw
 have hG:=hull_functional_bounded P A hPA hA hHull
 have hIns:∀S i j,ins (ins S i) j=ins (ins S j) i:=fun S i j=>state_insert_comm S (marks i) (marks j)
 obtain ⟨ha',hb',hf1,hf2⟩:=actual_marked_hull_fourth_budgets sup M A hAv hA R C hR hC hBox F MF t ht htA hTop net i0 P hPA hOne hD hHull p marks hp hp0 hMarks lam hLam hq rate topRate ha hRate hTest hTopRate
 have hσ:0<σ:=(root_spec sup 2 (by omega) var hVar).1
 have hσ2:σ*σ=var:=(root_two_square sup var (Std.le_of_lt hVar)).2
 have hRaw:0≤raw:=by
   have h1:=nonneg_sum (fun j=>p j*(secondOrderBudget p a b j*secondOrderBudget p a b j)) (fun j=>OrderedRing.mul_nonneg (hp0 j) (sq_nonneg _))
   unfold raw
   exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hLam) h1
 have hS:=root_two_square sup raw hRaw
 constructor
 · exact marked_variance_upper_from_fourth sup p ins (fun _=>False) hp hp0 hIns lam hLam G hG a ha' hf1
 · exact normalized_marked_gaussian_test sup Pgauss h hLip hk htk hl httk hhp hhm Q hv p ins (fun _=>False) hp hp0 hIns lam hLam G hG σ hσ hσ2.symm a b ha' (fun i j=>(hb' i j).1) hf1 hf2 d Sraw hS.1 (Std.le_of_eq hS.2.symm)
end R141ActualHullNormal
#print axioms R141ActualHullNormal.actual_marked_hull_normal_test

