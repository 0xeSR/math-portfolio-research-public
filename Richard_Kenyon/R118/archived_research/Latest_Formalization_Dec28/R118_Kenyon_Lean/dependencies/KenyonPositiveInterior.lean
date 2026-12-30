import KenyonFullComplexRootSpectrum
import KenyonRealTableFiber
namespace KenyonPositiveInterior
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonEvenTransport KenyonParityChambers KenyonMarginChamber KenyonChartValidity
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem finite_minimum (f:Nat→K)(m:Nat)(hm:0<m):
 ∃i,i<m∧∀j,j<m→f i≤f j:=by
 induction m with
 |zero=>omega
 |succ m ih=>
   by_cases hz:m=0
   · subst m
     refine ⟨0,by omega,?_⟩
     intro j hj
     have h:j=0:=by omega
     rw[h]
     exact Std.le_refl _
   · obtain ⟨i,hi,hMin⟩:=ih (by omega)
     by_cases h:f i≤f m
     · refine ⟨i,by omega,?_⟩
       intro j hj;by_cases he:j=m
       · subst j;exact h
       · exact hMin j (by omega)
     · refine ⟨m,by omega,?_⟩
       intro j hj;by_cases he:j=m
       · subst j;exact Std.le_refl _
       · have h1:=hMin j (by omega);grind
theorem finite_maximum (f:Nat→K)(m:Nat)(hm:0<m):
 ∃i,i<m∧∀j,j<m→f j≤f i:=by
 obtain ⟨i,hi,h⟩:=finite_minimum (fun i=> -f i) m hm
 exact ⟨i,hi,fun j hj=>by have h1:=h j hj;grind⟩
theorem product_positive (f:Nat→K)(m:Nat)(h:∀i,i<m→0<f i):0<productPrefix f m:=by
 induction m with
 |zero=>change 0<1;grind
 |succ m ih=>change 0<productPrefix f m*f m;exact OrderedRing.mul_pos (ih (fun i hi=>h i (by omega))) (h m (by omega))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem product_neg (f:Nat→K)(m:Nat):
 productPrefix (fun i=> -f i) m=(-1:K)^m*productPrefix f m:=by
 induction m with
 |zero=>change 1=(-1:K)^0*1;rw[Semiring.pow_zero];grind
 |succ m ih=>change productPrefix (fun i=> -f i) m*(-f m)=(-1:K)^(m+1)*(productPrefix f m*f m)
             rw[ih,Semiring.pow_succ];grind
theorem pow_positive (x:K)(hx:0<x)(n:Nat):0<x^n:=by
 induction n with
 |zero=>rw[Semiring.pow_zero];grind
 |succ n ih=>rw[Semiring.pow_succ];exact OrderedRing.mul_pos ih hx
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem neg_pow_square (n:Nat):(-1:K)^n*(-1)^n=1:=by
 rw[←pow_product]
 have h:(-1:K)*(-1)=1:=by grind
 rw[h]
 induction n with
 |zero=>rw[Semiring.pow_zero]
 |succ n ih=>rw[Semiring.pow_succ,ih];grind
theorem signed_far_eval (sup:SupExists (K:=K))(p:PolyCoeff K)(d:Nat)(B:K)(hB:0≤B)(sg:K)
 (hs:sg=1∨sg= -1)(hLead:p d≠0):
 ∃y:K,B<y∧(0<p d→0<sg^d*evalPoly p d (sg*y))∧(p d<0→sg^d*evalPoly p d (sg*y)<0):=by
 let f:=revP d (sliceCoeff p d)
 have hf:ScalarCont f:=by
   intro xs x hx
   exact conv_revP d (fun _=>sliceCoeff p d) (sliceCoeff p d) xs x (fun i=>conv_const _) hx
 classical
 let η:K:=(if 0<p d then p d else -p d)/2
 have hη:0<η:=by unfold η;split <;> grind
 obtain ⟨δ,hδ,hNear⟩:=continuous_local_from_seq sup f hf 0 η hη
 have hM:0<B+1:=by grind
 have hI:0<(B+1)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hM
 obtain ⟨e,he,hEδ,hEM⟩:=SmartLiftedTouch.positive_small δ ((B+1)⁻¹/2) hδ (by grind)
 let y:=e⁻¹
 have hy:0<y:=Field.IsOrdered.inv_pos_iff.mpr he
 have hcan:e*y=1:=Field.mul_inv_cancel (by grind)
 have hBny:B<y:=by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hEM (Std.le_of_lt hM)
   have h2:(B+1)⁻¹*(B+1)=1:=by grind
   have h3:e*(B+1)≤1/2:=by grind
   by_cases h:y>B
   · exact h
   · have h4:=OrderedRing.mul_le_mul_of_nonneg_left (show y≤B+1 by grind) (Std.le_of_lt he)
     grind
 have hs2:sg*sg=1:=by rcases hs with h|h <;> rw[h] <;> grind
 have hsg:sg≠0:=by grind
 have hsy:sg*y≠0:=by grind
 have hinv:(sg*y)⁻¹=sg*e:=by grind
 have hClose:Bound δ (sg*e-0):=by rcases hs with h|h <;> rw[h] <;> unfold Bound <;> grind
 have hRev:=hNear (sg*e) hClose
 change Bound η (revP d (sliceCoeff p d) (sg*e)-revP d (sliceCoeff p d) 0) at hRev
 rw[reverse_at_zero] at hRev
 change Bound η (revP d (sliceCoeff p d) (sg*e)-p d) at hRev
 have hId:=reverse_identity d (sliceCoeff p d) (sg*y) hsy
 rw[hinv,source_eval_horner,pow_product] at hId
 have hEq:sg^d*evalPoly p d (sg*y)*e^d=revP d (sliceCoeff p d) (sg*e):=by grind
 have hep:=pow_positive e he d
 refine ⟨y,hBny,?_,?_⟩
 · intro h
   have hη':η=p d/2:=by unfold η;rw[if_pos h]
   unfold Bound at hRev
   rw[hη',←hEq] at hRev
   by_cases hz:0<sg^d*evalPoly p d (sg*y)
   · exact hz
   · have hN:=OrderedRing.mul_nonneg (show 0≤ -(sg^d*evalPoly p d (sg*y)) by grind) (Std.le_of_lt hep)
     grind
 · intro h
   have hη':η= -(p d)/2:=by unfold η;rw[if_neg (by grind)]
   unfold Bound at hRev
   rw[hη',←hEq] at hRev
   by_cases hz:sg^d*evalPoly p d (sg*y)<0
   · exact hz
   · have hN:=OrderedRing.mul_nonneg (show 0≤sg^d*evalPoly p d (sg*y) by grind) (Std.le_of_lt hep)
     grind
end KenyonPositiveInterior
#print axioms KenyonPositiveInterior.signed_far_eval

namespace KenyonPositiveRoot
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonEvenTransport KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonPositiveInterior
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem source_eval_cont (p:PolyCoeff K)(d:Nat):ScalarCont (evalPoly p d):=by
 intro xs x hx
 have h:=eval_continuous d (sliceCoeff p d) xs x hx
 change Conv (fun i=>evalP d (sliceCoeff p d) (xs i)) (evalP d (sliceCoeff p d) x) at h
 simpa only[source_eval_horner] using h
theorem positive_outer_root (sup:SupExists (K:=K))(m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:ChartSafe m v)
 (hLead:FPoly v.R v.C m v.T (m-1)≠0):
 ∃k:K,evalPoly (FPoly v.R v.C m v.T) (m-1) k=0∧
 ((∀i,i<m→k<delta v.R v.C (i+1))∨(∀i,i<m→delta v.R v.C i+v.R i<k)):=by
 let p:=FPoly v.R v.C m v.T
 let d:=m-1
 let P:Nat→K:=fun i=>delta v.R v.C (i+1)
 let Q:Nat→K:=fun i=>delta v.R v.C i+v.R i
 have heval:∀x:K,evalPoly p d x=(v.T+x)*(Pval v.R v.C m x-Qval v.R v.C m x)-Pval v.R v.C m x:=
   fun x=>FPoly_eval v.R v.C m v.T x (by omega) hn.1 hn.2.1
 classical
 by_cases hSign:0<p d
 · obtain ⟨j,hj,hMax⟩:=finite_maximum Q m (by omega)
   let b:=Q j
   have hQ:Qval v.R v.C m b=0:=by
     unfold Qval;apply product_zero_at _ m j hj
     unfold b Q;grind
   have hP:0<Pval v.R v.C m b:=by
     unfold Pval;apply product_positive
     intro i hi
     have h:=hs.2.1 i j hi hj
     change P i<Q j at h
     unfold b P at *;grind
   have hF:evalPoly p d b<0:=by
     rw[heval b,hQ]
     have hT:v.T+b<1:=by unfold b Q;have h:=hs.2.2.2 j hj;grind
     have hneg:0<1-(v.T+b):=by grind
     have hprod:=OrderedRing.mul_pos hneg hP
     grind
   let B:K:=if 0≤b then b else 0
   have hB:0≤B:=by unfold B;split <;> grind
   have hb:b≤B:=by unfold B;split <;> grind
   obtain ⟨y,hy,hY,_⟩:=signed_far_eval sup p d B hB 1 (Or.inl rfl) hLead
   have h1:(1:K)^d=1:=by
     induction d with
     |zero=>rw[Semiring.pow_zero]
     |succ d ih=>rw[Semiring.pow_succ,ih];grind
   have hFy:0<evalPoly p d y:=by
     have h:=hY hSign
     rw[h1] at h
     change 0<1*evalPoly p d (1*y) at h
     have he:1*y=y:=by grind
     rw[he] at h
     grind
   obtain ⟨k,hk,hk2,h0⟩:=ivt sup (evalPoly p d) (source_eval_cont p d) b y (by grind) hF hFy
   exact ⟨k,h0,Or.inr (fun i hi=>by have h:=hMax i hi;change Q i≤b at h;grind)⟩
 · have hNeg:p d<0:=by grind
   obtain ⟨j,hj,hMin⟩:=finite_minimum P m (by omega)
   let b:=P j
   have hP:Pval v.R v.C m b=0:=by
     unfold Pval;apply product_zero_at _ m j hj
     unfold b P;grind
   have hPlus:0<productPrefix (fun i=>Q i-b) m:=by
     apply product_positive
     intro i hi
     have h:=hs.2.1 j i hj hi
     change b<Q i at h
     grind
   have hQ:Qval v.R v.C m b=(-1:K)^m*productPrefix (fun i=>Q i-b) m:=by
     unfold Qval
     have hh:(fun i=>b-delta v.R v.C i-v.R i)=(fun i=> -(Q i-b)):=by funext i;unfold Q;grind
     rw[hh,product_neg]
   have hsPow:(-1:K)^d*(-1)^m= -1:=by
     have hidx:m=d+1:=by unfold d;omega
     rw[hidx,Semiring.pow_succ]
     have h:=neg_pow_square (K:=K) d
     grind
   have hF:0<(-1:K)^d*evalPoly p d b:=by
     rw[heval b,hP,hQ]
     have ht:=hs.2.2.1 j hj
     change 0<v.T+b at ht
     have hp:=OrderedRing.mul_pos ht hPlus
     have he:(-1:K)^d*((v.T+b)*(0-(-1:K)^m*productPrefix (fun i=>Q i-b) m)-0)=(v.T+b)*productPrefix (fun i=>Q i-b) m:=by grind
     rw[he];exact hp
   let B:K:=if 0≤ -b then -b else 0
   have hB:0≤B:=by unfold B;split <;> grind
   have hb: -b≤B:=by unfold B;split <;> grind
   obtain ⟨y,hy,_,hY⟩:=signed_far_eval sup p d B hB (-1) (Or.inr rfl) hLead
   let f:K→K:=fun x=>(-1:K)^d*evalPoly p d x
   have hf:ScalarCont f:=by
     intro xs x hx
     exact conv_mul _ _ _ _ (conv_const _) (source_eval_cont p d xs x hx)
   have hFy:f (-y)<0:=by
     have h:=hY hNeg
     have hEq:(-1:K)*y= -y:=by grind
     rw[hEq] at h;exact h
   obtain ⟨k,hk,hk2,h0⟩:=ivt sup f hf (-y) b (by grind) hFy hF
   have hK:evalPoly p d k=0:=by
     unfold f at h0
     have hn:=pow_nonzero (-1:K) (by grind) d
     grind
   exact ⟨k,hK,Or.inl (fun i hi=>by have h:=hMin i hi;change b≤P i at h;grind)⟩
end KenyonPositiveRoot
#print axioms KenyonPositiveRoot.positive_outer_root

namespace KenyonPositiveWeights
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonEvenTransport KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonPositiveInterior KenyonPositiveRoot
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem div_positive (a b:K)(ha:0<a)(hb:0<b):0<a/b:=by
 have h:=OrderedRing.mul_pos ha (Field.IsOrdered.inv_pos_iff.mpr hb)
 have he:a/b=a*b⁻¹:=by grind
 rw[he];exact h
theorem div_lt_one (a b:K)(ha:a<b)(hb:0<b):a/b<1:=by
 have h:=OrderedRing.mul_lt_mul_of_pos_right ha (Field.IsOrdered.inv_pos_iff.mpr hb)
 have he:a/b=a*b⁻¹:=by grind
 have hcan:b*b⁻¹=1:=Field.mul_inv_cancel (by grind)
 rw[he,←hcan];exact h
theorem div_gt_one (a b:K)(ha:b<a)(hb:0<b):1<a/b:=by
 have h:=OrderedRing.mul_lt_mul_of_pos_right ha (Field.IsOrdered.inv_pos_iff.mpr hb)
 have he:a/b=a*b⁻¹:=by grind
 have hcan:b*b⁻¹=1:=Field.mul_inv_cancel (by grind)
 rw[he,←hcan];exact h
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem div_neg_neg (a b:K)(hb:b≠0):(-a)/(-b)=a/b:=by
 have h1:b*b⁻¹=1:=Field.mul_inv_cancel hb
 have h2:(-b)*(-b)⁻¹=1:=Field.mul_inv_cancel (by grind)
 grind
theorem ratio_below (p q k:K)(hp:k<p)(hq:p<q):0<(k-p)/(k-q)∧(k-p)/(k-q)<1:=by
 have h1:0<p-k:=by grind
 have h2:0<q-k:=by grind
 have he:(k-p)/(k-q)=(p-k)/(q-k):=by grind
 rw[he]
 exact ⟨div_positive _ _ h1 h2,div_lt_one _ _ (by grind) h2⟩
theorem ratio_above (p q k:K)(hq:q<k)(hp:p<q):0<(k-p)/(k-q)∧1<(k-p)/(k-q):=
 ⟨div_positive _ _ (by grind) (by grind),div_gt_one _ _ (by grind) (by grind)⟩
theorem inverse_positive_from_outer (m:Nat)(hm:0<m)(v:Margins K)(hs:ChartSafe m v)(k:K)
 (hQ:∀i,i<m→k-delta v.R v.C i-v.R i≠0)
 (hO:(∀i,i<m→k<delta v.R v.C (i+1))∨(∀i,i<m→delta v.R v.C i+v.R i<k)):
 0<inverseT v.R v.C m k∧∀i,i<m→0<inverseR v.R v.C k i∧0<inverseC v.R v.C m k i:=by
 let X:=inverseX v.R v.C k
 let t:=inverseT v.R v.C m k
 let A:Nat→K:=fun i=>(k-delta v.R v.C (i+1))/(k-delta v.R v.C i-v.R i)
 have hX0:X 0=1:=rfl
 have hrec:∀i,X (i+1)=X i*A i:=by
   intro i
   unfold X A
   rw[inverseX]
   grind
 have hRat:∀i,i<m→0<A i:=by
   intro i hi
   have hp:=hs.2.1 i i hi hi
   have he:A i=(k-delta v.R v.C (i+1))/(k-(delta v.R v.C i+v.R i)):=by unfold A;grind
   rw[he]
   rcases hO with h|h
   · exact (ratio_below _ _ _ (h i hi) hp).1
   · exact (ratio_above _ _ _ (h i hi) hp).1
 have hX:∀i,i≤m→0<X i:=by
   intro i;induction i with
   |zero=>intro _;rw[hX0];grind
   |succ i ih=>intro hi;rw[hrec];exact OrderedRing.mul_pos (ih (by omega)) (hRat i (by omega))
 have hT:X m=t:=inverseX_product v.R v.C k m hQ
 have ht:0<t:=by rw[←hT];exact hX m (by omega)
 refine ⟨ht,?_⟩
 intro i hi
 have hR:0<inverseR v.R v.C k i:=div_positive _ _ (hs.1 i hi).1 (hX i (by omega))
 refine ⟨hR,?_⟩
 change 0<(X (i+1)-X i)/(t-1)
 rcases hO with hBelow|hAbove
 · have hA:∀j,j<m→A j<1:=by
     intro j hj
     have hp:=hs.2.1 j j hj hj
     have he:A j=(k-delta v.R v.C (j+1))/(k-(delta v.R v.C j+v.R j)):=by unfold A;grind
     rw[he]
     exact (ratio_below _ _ _ (hBelow j hj) hp).2
   have hDec:∀j,j<m→X (j+1)<X j:=by
     intro j hj;rw[hrec]
     have h:=OrderedRing.mul_lt_mul_of_pos_left (hA j hj) (hX j (by omega))
     grind
   have hLe:∀j,j≤m→X j≤1:=by
     intro j;induction j with
     |zero=>intro _;rw[hX0];exact Std.le_refl _
     |succ j ih=>intro hj;exact Std.le_trans (Std.le_of_lt (hDec j (by omega))) (ih (by omega))
   have hT1:t<1:=by
     have h:=hDec (m-1) (by omega)
     have he:m-1+1=m:=by omega
     rw[he,hT] at h
     exact Std.lt_of_lt_of_le h (hLe (m-1) (by omega))
   have hN:0<X i-X (i+1):=by have h:=hDec i hi;grind
   have hD:0<1-t:=by grind
   have h1:X (i+1)-X i= -(X i-X (i+1)):=by grind
   have h2:t-1= -(1-t):=by grind
   rw[h1,h2,div_neg_neg _ _ (by grind)]
   exact div_positive _ _ hN hD
 · have hA:∀j,j<m→1<A j:=by
     intro j hj
     have hp:=hs.2.1 j j hj hj
     have he:A j=(k-delta v.R v.C (j+1))/(k-(delta v.R v.C j+v.R j)):=by unfold A;grind
     rw[he]
     exact (ratio_above _ _ _ (hAbove j hj) hp).2
   have hInc:∀j,j<m→X j<X (j+1):=by
     intro j hj;rw[hrec]
     have h:=OrderedRing.mul_lt_mul_of_pos_left (hA j hj) (hX j (by omega))
     grind
   have hLe:∀j,j≤m→1≤X j:=by
     intro j;induction j with
     |zero=>intro _;rw[hX0];exact Std.le_refl _
     |succ j ih=>intro hj;exact Std.le_trans (ih (by omega)) (Std.le_of_lt (hInc j (by omega)))
   have hT1:1<t:=by
     have h:=hInc (m-1) (by omega)
     have he:m-1+1=m:=by omega
     rw[he,hT] at h
     exact Std.lt_of_le_of_lt (hLe (m-1) (by omega)) h
   exact div_positive _ _ (by have h:=hInc i hi;grind) (by grind)
theorem positive_target_inverse (sup:SupExists (K:=K))(m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:ChartSafe m v)
 (hLead:FPoly v.R v.C m v.T (m-1)≠0):
 ∃r c:Nat→K,∃t:K,0<t∧(∀i,i<m→0<r i∧0<c i)∧
 pre c m=1∧(∀i,i<m→rowSum r c t m i=v.R i∧colSum r c t m i=v.C i)∧triangular r c t m=v.T:=by
 obtain ⟨k,hRoot,hOuter⟩:=positive_outer_root sup m hm v hn hs hLead
 obtain ⟨hP,hQ,hD⟩:=chart_safe_root m (by omega) v hn hs k hRoot
 obtain ⟨hT,hPos⟩:=inverse_positive_from_outer m (by omega) v hs k hQ hOuter
 obtain ⟨_,_,hc,hMr,hSum,hTri,hK⟩:=chart_safe_inverse m (by omega) v hn hs k hRoot
 exact ⟨_,_,_,hT,hPos,hc,fun i hi=>⟨(hMr i hi).2.2.1,(hMr i hi).2.2.2⟩,hTri⟩
end KenyonPositiveWeights
#print axioms KenyonPositiveWeights.positive_target_inverse

