import R141FixedGatedMoments
import R141FixedMarkedEvents
namespace R141FixedHullGrowth
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141ReachableMarkBounds R141PoissonMarked R141PoissonCovariance R141MarkedEmptiness R141ScaleExponential R141ScaleLocalization R141CapSupport R141RealExponential R141MarkedLocalizationFourth R141Stein R141ActualHullLocalization R141LocalizationMoments R141FixedGatedMoments R141FixedMarkedEvents R141PolarMain R141PolarGeometry R141CapCutVolume
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem growth_polynomial_mono (x y g M:K)(n:Nat)(_hx:0≤x)(hy:0≤y)(_hg:0≤g)(hM:0≤M)(hxy:y≤x+g)(D:K):
 y*y+2*(n:K)*y*M+(n:K)*D+(n:K)*(n:K)*M*M≤
 (x+g)*(x+g)+2*(n:K)*(x+g)*M+(n:K)*D+(n:K)*(n:K)*M*M:=by
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hxy hy
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hxy (show 0≤x+g by grind)
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left hxy (show 0≤2*(n:K)*M by have h:=OrderedRing.mul_nonneg (nat_nonnegative (K:=K) n) hM;grind)
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_growth_polynomial {m:Nat}(p g:Fin m→K)(hp:sumV p=1)(n:Nat)(x M D:K)
 (hM:M=sumV (fun i=>p i*g i))(hD:D=sumV (fun i=>p i*(g i*g i))):
 sumV (fun i=>p i*((x+g i)*(x+g i)+2*(n:K)*(x+g i)*M+(n:K)*D+(n:K)*(n:K)*M*M))=
 x*x+2*((n+1:Nat):K)*x*M+((n+1:Nat):K)*D+((n+1:Nat):K)*((n+1:Nat):K)*M*M-M*M:=by
 let C:=x*x+2*(n:K)*x*M+(n:K)*D+(n:K)*(n:K)*M*M
 have he:(fun i=>p i*((x+g i)*(x+g i)+2*(n:K)*(x+g i)*M+(n:K)*D+(n:K)*(n:K)*M*M))=
   (fun i=>C*p i+(2*x+2*(n:K)*M)*(p i*g i)+p i*(g i*g i)):=by funext i;unfold C;grind
 rw[he,sumV_add,sumV_add,sumV_scale,sumV_scale,hp,←hM,←hD]
 unfold C
 grind
theorem iter_growth_second {S:Type}{m:Nat}(p:Fin m→K)(hp:sumV p=1)(hp0:∀i,0≤p i)
 (ins:S→Fin m→S)(R:S→Prop)(hR:∀z,R z→∀i,R (ins z i))
 (delta:S→K)(h0:∀z,R z→0≤delta z)(g:Fin m→K)(hg:∀i,0≤g i)
 (hstep:∀z,R z→∀i,delta (ins z i)≤delta z+g i)(n:Nat)(z:S)(hz:R z):
 let M:=sumV (fun i=>p i*g i)
 let D:=sumV (fun i=>p i*(g i*g i))
 iterStep (markStep p ins) n (square delta) z≤delta z*delta z+2*(n:K)*delta z*M+(n:K)*D+(n:K)*(n:K)*M*M:=by
 dsimp
 let M:=sumV (fun i=>p i*g i)
 let D:=sumV (fun i=>p i*(g i*g i))
 have hM:0≤M:=nonneg_sum _ (fun i=>OrderedRing.mul_nonneg (hp0 i) (hg i))
 induction n generalizing z with
 |zero=>change delta z*delta z≤delta z*delta z+2*((0:Nat):K)*delta z*M+((0:Nat):K)*D+((0:Nat):K)*((0:Nat):K)*M*M;grind
 |succ n ih=>
   change sumV (fun i=>p i*iterStep (markStep p ins) n (square delta) (ins z i))≤_
   have h:=R141Packing.sum_le (fun i=>p i*iterStep (markStep p ins) n (square delta) (ins z i))
      (fun i=>p i*((delta z+g i)*(delta z+g i)+2*(n:K)*(delta z+g i)*M+(n:K)*D+(n:K)*(n:K)*M*M)) (fun i=>
         OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans (ih (ins z i) (hR z hz i)) (growth_polynomial_mono (delta z) (delta (ins z i)) (g i) M n (h0 z hz) (h0 _ (hR z hz i)) (hg i) hM (hstep z hz i) D)) (hp0 i))
   rw[weighted_growth_polynomial p g hp n (delta z) M D rfl rfl] at h
   apply Std.le_trans h
   have hm:0≤M*M:=sq_nonneg M
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_square_sum {m:Nat}(p f:Fin m→K):
 (sumV (fun i=>p i*f i))*(sumV (fun i=>p i*f i))=
 sumV (fun i=>sumV (fun j=>(p i*p j)*(f i*f j))):=by
 let A:=sumV (fun i=>p i*f i)
 have he:∀i,sumV (fun j=>(p i*p j)*(f i*f j))=(p i*f i)*A:=by
   intro i
   have h:(fun j=>(p i*p j)*(f i*f j))=(fun j=>(p i*f i)*(p j*f j)):=by funext j;grind
   rw[h,sumV_scale]
 rw[funext he]
 have he':(fun i=>p i*f i*A)=(fun i=>A*(p i*f i)):=by funext i;grind
 rw[he',sumV_scale]
theorem expected_weighted_growth_bounds {S:Type}{m:Nat}(Q:Expectation S K)(p:Fin m→K)(hp0:∀i,0≤p i)
 (g:Fin m→S→K)(hg:∀i,Q.valid (g i))(a:Fin m→K)
 (h2:∀i,second Q (g i)≤a i*a i)(hCross:∀i j,cross Q (g i) (g j)≤a i*a j):
 let M:=fun z=>sumV (fun i=>p i*g i z)
 let D:=fun z=>sumV (fun i=>p i*(g i z*g i z))
 Q.valid M∧Q.valid D∧Q.E D≤sumV (fun i=>p i*(a i*a i))∧
 Q.E (square M)≤(sumV (fun i=>p i*a i))*(sumV (fun i=>p i*a i)):=by
 dsimp
 let M:=fun z=>sumV (fun i=>p i*g i z)
 let D:=fun z=>sumV (fun i=>p i*(g i z*g i z))
 have hM:Q.valid M:=finite_sum_valid Q.toDomain _ (fun i=>Q.scale _ _ (hg i))
 have hD:Q.valid D:=finite_sum_valid Q.toDomain _ (fun i=>Q.scale _ _ (Q.mul _ _ (hg i) (hg i)))
 refine ⟨hM,hD,?_,?_⟩
 · change Q.E D≤_
   unfold D
   rw[expectation_finite_sum Q _ (fun i=>Q.scale _ _ (Q.mul _ _ (hg i) (hg i)))]
   have h:∀i,Q.E (fun z=>p i*(g i z*g i z))=p i*second Q (g i):=by intro i;rw[Q.linear_scale _ _ (Q.mul _ _ (hg i) (hg i))];rfl
   rw[funext h]
   exact R141Packing.sum_le _ _ (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (h2 i) (hp0 i))
 · change Q.E (square M)≤_
   have hEq:square M=(fun z=>sumV (fun i=>sumV (fun j=>(p i*p j)*(g i z*g j z)))):=by
     funext z;exact weighted_square_sum p (fun i=>g i z)
   rw[hEq]
   have hf:∀i j,Q.valid (fun z=>(p i*p j)*(g i z*g j z)):=fun i j=>Q.scale _ _ (Q.mul _ _ (hg i) (hg j))
   rw[expectation_finite_sum Q _ (fun i=>finite_sum_valid Q.toDomain _ (hf i))]
   have he:∀i,Q.E (fun z=>sumV (fun j=>(p i*p j)*(g i z*g j z)))=sumV (fun j=>(p i*p j)*cross Q (g i) (g j)):=by
     intro i
     rw[expectation_finite_sum Q _ (hf i)]
     congr 1;funext j
     rw[Q.linear_scale _ _ (Q.mul _ _ (hg i) (hg j))]
     rfl
   rw[funext he,weighted_square_sum p a]
   exact R141Packing.sum_le _ _ (fun i=>R141Packing.sum_le _ _ (fun j=>OrderedRing.mul_le_mul_of_nonneg_left (hCross i j) (OrderedRing.mul_nonneg (hp0 i) (hp0 j))))
theorem reachable_hull_mono {d:Nat}(P:Volume (V (K:=K) d) K)(A S T:V (K:=K) d→Prop)
 (hHull:∀S,Reach A S→P.valid (indicator (Hull S)))(hS:Reach A S)(hT:Reach A T)(hST:∀x,S x→T x):
 actualHullFunctional P A S≤actualHullFunctional P A T:=by
 rw[actualHullFunctional_eq P A S hS,actualHullFunctional_eq P A T hT]
 exact vol_mono P _ _ (hHull S hS) (hHull T hT) (hull_mono S T hST)
theorem actual_fixed_hull_growth (sup:SupExists (K:=K)){d m q J N:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hA:Convex A)
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (t:K)(ht:0<t)(htA:t<M.vol A)(hTop:scaleHeight t J<M.vol A)
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)(i0:Fin d)
 (P:Volume (V (K:=K) d) K)(hOne:P.I (fun _=>1)=1)(hD:∀i,P.valid (indicator (net.D i)))
 (hHull:∀S,Reach A S→P.valid (indicator (Hull S)))
 (p:Fin N→K)(marks:Fin N→V (K:=K) d)(hp:sumV p=1)(hp0:∀i,0≤p i)(hMarks:∀i,A (marks i))
 (r k:Nat)(hq:0<q)(rate:Fin m→K)(topRate:K)(ha:∀i,0≤rate i)(hRate:0≤topRate)
 (hTest:∀i j,rate i≤(r:K)*hitMass p marks (net.test i j))
 (hTopRate:∀i,net.level i=J→topRate≤rate i):
 let ins:=fun z i=>stateInsert z (marks i)
 let G:=actualHullFunctional P A
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 let a:=capFirstBudget P net.D w wTop
 iterStep (markStep p ins) r (fun S=>iterStep (markStep p ins) k (fun T=>(G T-G S)*(G T-G S)) S) (fun _=>False)≤
 (k:K)*sumV (fun i=>p i*(a (marks i)*a (marks i)))+(k:K)*(k:K)*(sumV (fun i=>p i*a (marks i))*sumV (fun i=>p i*a (marks i))):=by
 dsimp
 classical
 let ins:=fun z i=>stateInsert z (marks i)
 let G:=actualHullFunctional P A
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 let a:=capFirstBudget P net.D w wTop
 let Q:=fixedExpectation p ins (fun _=>False) hp hp0 r
 let g:=fun x S=>gated P net.D (fun i=>activeCap net S i∧net.D i x) (topEvent net S)
 obtain ⟨hw,hwt,hPr,hTopPr⟩:=actual_fixed_scale_empty_weights sup net p marks hp hp0 r hq rate topRate ha hRate hTest hTopRate
 obtain ⟨hg,hgn,h2,hcross⟩:=gated_second_cross P Q net.D hD hOne (fun i S=>activeCap net S i) (topEvent net) w wTop hw hwt (fun i=>indicator_ub _) (indicator_ub _) hPr hTopPr
 let Dv:=fun S=>sumV (fun i=>p i*(g (marks i) S*g (marks i) S))
 let Mv:=fun S=>sumV (fun i=>p i*g (marks i) S)
 let rhs:=fun S=>(k:K)*Dv S+(k:K)*(k:K)*(Mv S*Mv S)
 have hReach:∀S,Reach A S→∀i,Reach A (ins S i):=fun S hs i=>reach_insert A S _ hs (hMarks i)
 have hInc:∀S i x,S x→ins S i x:=by intro S i x hx;exact Or.inl hx
 have hPt:∀S,Reach A S→iterStep (markStep p ins) k (fun T=>(G T-G S)*(G T-G S)) S≤rhs S:=by
   intro S hS
   let R':(V (K:=K) d→Prop)→Prop:=fun T=>Reach A T∧∀x,S x→T x
   have hR':∀T,R' T→∀i,R' (ins T i):=fun T hT i=>⟨hReach T hT.1 i,fun x hx=>hInc T i x (hT.2 x hx)⟩
   let delta:=fun T=>G T-G S
   have h0:∀T,R' T→0≤delta T:=by
     intro T hT
     have h:=reachable_hull_mono P A S T hHull hS hT.1 hT.2
     unfold delta
     grind
   have hStep:∀T,R' T→∀i,delta (ins T i)≤delta T+g (marks i) S:=by
     intro T hT i
     have hL:=reachable_first_actual_localization sup M A hAv hA R C hR hC hBox F MF t ht htA hTop net i0 P hOne hD hHull T hT.1 (marks i) (hMarks i)
     have hG:=scale_gated_decreasing net P hD hOne S T hT.2 (marks i)
     have h:=Std.le_trans hL.2 hG
     change G (ins T i)-G T≤g (marks i) S at h
     unfold delta
     grind
   have h:=iter_growth_second p hp hp0 ins R' hR' delta h0 (fun i=>g (marks i) S) (fun i=>hgn _ _) hStep k S ⟨hS,fun _ hx=>hx⟩
   change iterStep (markStep p ins) k (square delta) S≤delta S*delta S+2*(k:K)*delta S*Mv S+(k:K)*Dv S+(k:K)*(k:K)*Mv S*Mv S at h
   have he:delta S=0:=by unfold delta;grind
   rw[he] at h
   have he2:(0:K)*0+2*(k:K)*0*Mv S+(k:K)*Dv S+(k:K)*(k:K)*Mv S*Mv S=rhs S:=by unfold rhs;grind
   rwa[he2] at h
 have hAll:=iter_reachable_mono p hp0 ins (Reach A) hReach _ rhs hPt r (fun _=>False) (reach_empty A)
 have hMom:=expected_weighted_growth_bounds Q p hp0 (fun i=>g (marks i)) (fun i=>hg _) (fun i=>a (marks i)) (fun i=>h2 _) (fun i j=>hcross _ _)
 change _≤Q.E rhs at hAll
 have hK:0≤(k:K):=nat_nonnegative k
 have hKK:0≤(k:K)*(k:K):=sq_nonneg _
 have hEq:Q.E rhs=(k:K)*Q.E Dv+(k:K)*(k:K)*Q.E (square Mv):=by
   unfold rhs
   rw[Q.linear_add _ _ (Q.scale _ _ hMom.2.1) (Q.scale _ _ (Q.mul _ _ hMom.1 hMom.1)),Q.linear_scale _ _ hMom.2.1,Q.linear_scale _ _ (Q.mul _ _ hMom.1 hMom.1)]
   rfl
 rw[hEq] at hAll
 exact Std.le_trans hAll (by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hMom.2.2.1 hK
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hMom.2.2.2 hKK
   grind)
end R141FixedHullGrowth
#print axioms R141FixedHullGrowth.iter_growth_second

#print axioms R141FixedHullGrowth.actual_fixed_hull_growth

