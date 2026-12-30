import KenyonMarginChamber
namespace KenyonChartValidity
open Lean.Grind R04PauliOperator SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def ChartSafe (m:Nat)(v:Margins K):Prop:=
 (∀i,i<m→0<v.R i∧0<v.C i)∧
 (∀i j,i<m→j<m→delta v.R v.C (i+1)<delta v.R v.C j+v.R j)∧
 (∀i,i<m→0<v.T+delta v.R v.C (i+1))∧
 (∀i,i<m→v.T+delta v.R v.C i+v.R i<1)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem product_zero_at (a:Nat→K)(m i:Nat)(hi:i<m)(hz:a i=0):productPrefix a m=0:=by
 induction m with
 |zero=>omega
 |succ m ih=>
   change productPrefix a m*a m=0
   by_cases he:i=m
   · subst i;rw[hz];grind
   · rw[ih (by omega)];grind
theorem chart_safe_root (m:Nat)(hm:0<m)(v:Margins K)(hn:Normalized m v)(hs:ChartSafe m v)(k:K)
 (hF:evalPoly (FPoly v.R v.C m v.T) (m-1) k=0):
 (∀i,i<m→k-delta v.R v.C (i+1)≠0)∧
 (∀i,i<m→k-delta v.R v.C i-v.R i≠0)∧Pval v.R v.C m k-Qval v.R v.C m k≠0:=by
 rw[FPoly_eval _ _ _ _ _ hm hn.1 hn.2.1] at hF
 have hP:∀i,i<m→k-delta v.R v.C (i+1)≠0:=by
   intro i hi hzi
   have hki:k=delta v.R v.C (i+1):=by grind
   have hQ:Qval v.R v.C m k≠0:=by
     unfold Qval;apply product_prefix_nonzero
     intro j hj;have h:=hs.2.1 i j hi hj;grind
   have hp:Pval v.R v.C m k=0:=product_zero_at _ m i hi hzi
   have ht:=hs.2.2.1 i hi
   rw[hp] at hF
   have ht0:v.T+k=0:=by grind
   rw[←hki,ht0] at ht
   exact Std.lt_irrefl ht
 have hQ:∀i,i<m→k-delta v.R v.C i-v.R i≠0:=by
   intro i hi hzi
   have hki:k=delta v.R v.C i+v.R i:=by grind
   have hp:Pval v.R v.C m k≠0:=product_prefix_nonzero _ _ hP
   have hq:Qval v.R v.C m k=0:=product_zero_at _ m i hi hzi
   have ht:=hs.2.2.2 i hi
   rw[hq] at hF
   have ht1:v.T+k=1:=by grind
   have ht2:v.T+k<1:=by rw[hki];grind
   rw[ht1] at ht2
   exact Std.lt_irrefl ht2
 have hp:Pval v.R v.C m k≠0:=product_prefix_nonzero _ _ hP
 exact ⟨hP,hQ,by grind⟩
theorem chart_safe_inverse (m:Nat)(hm:0<m)(v:Margins K)(hn:Normalized m v)(hs:ChartSafe m v)(k:K)
 (hF:evalPoly (FPoly v.R v.C m v.T) (m-1) k=0):
 let t:=inverseT v.R v.C m k
 let r:=inverseR v.R v.C k
 let c:=inverseC v.R v.C m k
 t≠0∧t≠1∧pre c m=1∧
 (∀i,i<m→r i≠0∧c i≠0∧rowSum r c t m i=v.R i∧colSum r c t m i=v.C i)∧
 sumOn (List.range m) (rowSum r c t m)=1∧triangular r c t m=v.T∧kval r t m=k:=by
 obtain ⟨hP,hQ,hD⟩:=chart_safe_root m hm v hn hs k hF
 have hInv:=rational_inverse_exact v.R v.C m k hP hQ hD hn.1 hn.2.1
 obtain ⟨ht,ht1,hc,hMarg,hSum,hTri,hK⟩:=hInv
 have hEq:=FPoly_eval v.R v.C m v.T k hm hn.1 hn.2.1
 rw[hF] at hEq
 have hT:Pval v.R v.C m k/(Pval v.R v.C m k-Qval v.R v.C m k)-k=v.T:=by grind
 exact ⟨ht,ht1,hc,fun i hi=>⟨(inverse_nonzero_weights _ _ _ i _ hi hP hQ hD (by have h:=(hs.1 i hi).1;grind) (by have h:=(hs.1 i hi).2;grind)).1,
   (inverse_nonzero_weights _ _ _ i _ hi hP hQ hD (by have h:=(hs.1 i hi).1;grind) (by have h:=(hs.1 i hi).2;grind)).2,(hMarg i hi).1,(hMarg i hi).2⟩,
   hSum,hTri.trans hT,hK⟩
end KenyonChartValidity
#print axioms KenyonChartValidity.chart_safe_root
#print axioms KenyonChartValidity.chart_safe_inverse

namespace KenyonChartOpen
open Lean.Grind R04PauliOperator SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem delta_control (m:Nat)(u v:Margins K)(e:K)(he:0<e)(heq:∀i,i<m→u.R i=u.C i)
 (hClose:MarginClose m u v e):
 ∀j,j≤m→Bound (2*(m:K)*e) (delta v.R v.C j):=by
 have hLocal:∀j,j≤m→Bound (2*(j:K)*e) (delta v.R v.C j):=by
   intro j;induction j with
   |zero=>intro _;unfold delta pre Bound;rw[Semiring.natCast_zero];grind
   |succ j ih=>
     intro hj
     have h1:=ih (by omega)
     have h2:Bound (2*e) (v.R j-v.C j):=by
       have h3:=(hClose.2 j (by omega)).1
       have h4:=(hClose.2 j (by omega)).2
       have h5:=heq j (by omega)
       unfold Bound at h3 h4 ⊢;grind
     rw[delta_succ,Semiring.natCast_succ]
     unfold Bound at h1 h2 ⊢;grind
 intro j hj
 have h1:=hLocal j hj
 have h2:=nat_le (K:=K) hj
 have h3:2*(j:K)*e≤2*(m:K)*e:=by
   have h4:=OrderedRing.mul_le_mul_of_nonneg_left h2 (show (0:K)≤2 by grind)
   exact OrderedRing.mul_le_mul_of_nonneg_right h4 (Std.le_of_lt he)
 unfold Bound at h1 ⊢;grind
theorem chart_safe_neighborhood (m:Nat)(u:Margins K)
 (hU:∀i,i<m→0<u.R i∧u.R i=u.C i∧u.T<1-u.R i)(ht:0<u.T):
 ∃e:K,0<e∧∀v:Margins K,MarginClose m u v e→ChartSafe m v:=by
 let M:K:=4*(m:K)+3
 have hm0:=nat_nonnegative (K:=K) m
 have hM:0<M:=by unfold M;grind
 obtain ⟨e,he,hE⟩:=finite_radius (fun i:Fin m=>fun q=>M*q<u.R i.val∧M*q<1-u.T-u.R i.val∧M*q<u.T) (by
   intro i
   have hh:=hU i.val i.isLt
   obtain ⟨a,ha,h1,h2⟩:=SmartLiftedTouch.positive_small (u.R i.val) (1-u.T-u.R i.val) hh.1 (by grind)
   obtain ⟨b,hb,h3,h4⟩:=SmartLiftedTouch.positive_small a u.T ha ht
   have hm:0< M⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hM
   let q:=b*M⁻¹/2
   have hq:0<q:=by unfold q;have h:=OrderedRing.mul_pos hb hm;grind
   have hMq:M*q=b/2:=by unfold q;grind
   refine ⟨q,hq,?_⟩
   rw[hMq]
   grind) (by
   intro i a b ha hab hb
   have h:=OrderedRing.mul_le_mul_of_nonneg_left hab (Std.le_of_lt hM)
   grind)
 refine ⟨e,he,?_⟩
 intro v hClose
 have hD:=delta_control m u v e he (fun i hi=>(hU i hi).2.1) hClose
 have hT:=hClose.1
 unfold Bound at hT
 have hmE:0≤(m:K)*e:=OrderedRing.mul_nonneg hm0 (Std.le_of_lt he)
 refine ⟨?_,?_,?_,?_⟩
 · intro i hi
   have h1:=hE ⟨i,hi⟩
   have h2:=hClose.2 i hi
   have h3:=(hU i hi).2.1
   unfold Bound at h2
   unfold M at h1
   grind
 · intro i j hi hj
   have h1:=hD (i+1) (by omega)
   have h2:=hD j (by omega)
   have h3:=(hClose.2 j hj).1
   have h4:=hE ⟨j,hj⟩
   unfold Bound at h1 h2 h3
   unfold M at h4
   grind
 · intro i hi
   have h1:=hD (i+1) (by omega)
   have h2:=hE ⟨i,hi⟩
   unfold Bound at h1
   unfold M at h2
   grind
 · intro i hi
   have h1:=hD i (by omega)
   have h2:=hE ⟨i,hi⟩
   have h3:=(hClose.2 i hi).1
   unfold Bound at h1 h3
   unfold M at h2
   grind
theorem full_valid_open_parity (sup:SupExists (K:=K))(m s:Nat)(hm:2*s+2≤m):
 ∃u:Margins K,Normalized m u∧(∀i,i<m→0<u.R i∧u.R i=u.C i∧u.T<1-u.R i)∧0<u.T∧
 ∃e:K,0<e∧∀v:Margins K,Normalized m v→MarginClose m u v e→
   ExactCount m (m-1-2*s) v∧ChartSafe m v:=by
 obtain ⟨u,hn,hU,ht,hCount,δ,hδ,hNear⟩:=full_open_parity_counts sup m s hm
 obtain ⟨d,hd,hSafe⟩:=chart_safe_neighborhood m u hU ht
 obtain ⟨e,he,h1,h2⟩:=SmartLiftedTouch.positive_small δ d hδ hd
 refine ⟨u,hn,hU,ht,e,he,?_⟩
 intro v hv hc
 have hmono:∀b:K,e≤b→MarginClose m u v b:=by
   intro b hb
   refine ⟨?_,?_⟩
   · have h:=hc.1;unfold Bound at h ⊢;grind
   · intro i hi
     have h:=hc.2 i hi;unfold Bound at h ⊢;grind
 exact ⟨hNear v hv (hmono δ h1),hSafe v (hmono d h2)⟩
end KenyonChartOpen
#print axioms KenyonChartOpen.chart_safe_neighborhood
#print axioms KenyonChartOpen.full_valid_open_parity

