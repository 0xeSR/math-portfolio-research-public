import KenyonRealTableFiber
import R118Gauge
import KenyonFullComplexRootSpectrum
namespace KenyonAlgebraicFiber
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Complete R118Gauge KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonIndependentTable KenyonNormalizedClassification KenyonRealTableFiber
variable {K:Type} [Field K]
local instance:NatCast K:=Semiring.natCast
def AlgebraicSafe (m:Nat)(v:Margins K):Prop:=
 (∀i,i<m→v.R i≠0∧v.C i≠0)∧
 (∀i j,i<m→j<m→delta v.R v.C (i+1)≠delta v.R v.C j+v.R j)∧
 (∀i,i<m→v.T+delta v.R v.C (i+1)≠0)∧
 (∀i,i<m→v.T+delta v.R v.C i+v.R i≠1)
theorem algebraic_root (m:Nat)(hm:0<m)(v:Margins K)(hn:Normalized m v)(hs:AlgebraicSafe m v)(k:K)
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
   exact ht (by rw[←hki];exact ht0)
 have hQ:∀i,i<m→k-delta v.R v.C i-v.R i≠0:=by
   intro i hi hzi
   have hki:k=delta v.R v.C i+v.R i:=by grind
   have hp:Pval v.R v.C m k≠0:=product_prefix_nonzero _ _ hP
   have hq:Qval v.R v.C m k=0:=product_zero_at _ m i hi hzi
   have ht:=hs.2.2.2 i hi
   rw[hq] at hF
   have ht1:v.T+k=1:=by grind
   exact ht (by have h:=hki;grind)
 have hp:Pval v.R v.C m k≠0:=product_prefix_nonzero _ _ hP
 exact ⟨hP,hQ,by grind⟩
theorem algebraic_inverse (m:Nat)(hm:0<m)(v:Margins K)(hn:Normalized m v)(hs:AlgebraicSafe m v)(k:K)
 (hF:evalPoly (FPoly v.R v.C m v.T) (m-1) k=0):
 let t:=inverseT v.R v.C m k
 let r:=inverseR v.R v.C k
 let c:=inverseC v.R v.C m k
 t≠0∧t≠1∧pre c m=1∧
 (∀i,i<m→r i≠0∧c i≠0∧rowSum r c t m i=v.R i∧colSum r c t m i=v.C i)∧
 sumOn (List.range m) (rowSum r c t m)=1∧triangular r c t m=v.T∧kval r t m=k:=by
 obtain ⟨hP,hQ,hD⟩:=algebraic_root m hm v hn hs k hF
 have hInv:=rational_inverse_exact v.R v.C m k hP hQ hD hn.1 hn.2.1
 obtain ⟨ht,ht1,hc,hMarg,hSum,hTri,hK⟩:=hInv
 have hEq:=FPoly_eval v.R v.C m v.T k hm hn.1 hn.2.1
 rw[hF] at hEq
 have hT:Pval v.R v.C m k/(Pval v.R v.C m k-Qval v.R v.C m k)-k=v.T:=by grind
 exact ⟨ht,ht1,hc,fun i hi=>⟨(inverse_nonzero_weights _ _ _ i _ hi hP hQ hD (hs.1 i hi).1 (hs.1 i hi).2).1,
   (inverse_nonzero_weights _ _ _ i _ hi hP hQ hD (hs.1 i hi).1 (hs.1 i hi).2).2,(hMarg i hi).1,(hMarg i hi).2⟩,
   hSum,hTri.trans hT,hK⟩

theorem algebraic_forward (m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:AlgebraicSafe m v)
 (hLead:FPoly v.R v.C m v.T (m-1)≠0)(r c:Nat→K)(t:K)(h:Target m v r c t):
 let k:=kval r t m
 evalPoly (FPoly v.R v.C m v.T) (m-1) k=0∧
 t=inverseT v.R v.C m k∧∀i,i<m→r i=inverseR v.R v.C k i∧c i=inverseC v.R v.C m k i:=by
 rcases h with ⟨hc,ht0,hmarg,hTri⟩
 have hN:sumOn (List.range m) (rowSum r c t m)=1:=by
   rw[←prefix_range,prefix_agree _ v.R m (fun i hi=>(hmarg i hi).1),hn.1]
 have ht1:t≠1:=by
   intro ht;subst t
   have htble:∀i j,i<m→j<m→table r c 1 i j=table v.R v.C 1 i j:=by
     intro i j hi hj
     rw[t_one_table_unique r c m hc hN i j hi hj,(hmarg i hi).1,(hmarg j hj).2]
     unfold table;split <;> grind
   have hT:triangular r c 1 m=triangular v.R v.C 1 m:=(table_eq_marginals r c v.R v.C 1 1 m htble).2.2
   rw[hTri] at hT
   have hLeadEq:=FPoly_lead_independent v.R v.C m hm hn.1 hn.2.1 v.T
   exact hLead (by rw[hLeadEq,hT];grind)
 let R:=rowSum r c t m
 let C:=colSum r c t m
 let k:=kval r t m
 have hR:∀i,i<m→R i≠0:=by
   intro i hi;have h1:=(hmarg i hi).1;have h2:=(hs.1 i hi).1
   change R i=v.R i at h1;rw[h1];exact h2
 have hC:∀i,i<m→C i≠0:=by
   intro i hi;have h1:=(hmarg i hi).2;have h2:=(hs.1 i hi).2
   change C i=v.C i at h1;rw[h1];exact h2
 obtain ⟨hp,hq,hd,ht,htri,hinv⟩:=complete_normalized_elimination r c t m hc ht1 ht0 hN hR hC
 obtain ⟨hP,hQ⟩:=P_Q_agree R C v.R v.C m k (fun i hi=>(hmarg i hi).1) (fun i hi=>(hmarg i hi).2)
 change triangular r c t m=Pval R C m k/(Pval R C m k-Qval R C m k)-k at htri
 rw[hTri,hP,hQ] at htri
 change Pval R C m k-Qval R C m k≠0 at hd
 rw[hP,hQ] at hd
 have hRoot:evalPoly (FPoly v.R v.C m v.T) (m-1) k=0:=by
   rw[FPoly_eval _ _ _ _ _ (by omega) hn.1 hn.2.1]
   grind
 have hIA:=inverse_agree R C v.R v.C m k (fun i hi=>(hmarg i hi).1) (fun i hi=>(hmarg i hi).2)
 have ht':t=inverseT R C m k:=ht
 rw[hIA.1] at ht'
 refine ⟨hRoot,ht',?_⟩
 intro i hi
 have hIn:=hinv i hi
 have hAg:=hIA.2 i hi
 exact ⟨hIn.1.symm.trans hAg.1,hIn.2.symm.trans hAg.2⟩
theorem algebraic_reverse (m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:AlgebraicSafe m v)(k:K)
 (hRoot:evalPoly (FPoly v.R v.C m v.T) (m-1) k=0):
 let r:=inverseR v.R v.C k
 let c:=inverseC v.R v.C m k
 let t:=inverseT v.R v.C m k
 Target m v r c t∧kval r t m=k:=by
 obtain ⟨ht,ht1,hc,hMr,hSum,hT,hK⟩:=algebraic_inverse m (by omega) v hn hs k hRoot
 exact ⟨⟨hc,ht,fun i hi=>⟨(hMr i hi).2.2.1,(hMr i hi).2.2.2⟩,hT⟩,hK⟩

theorem alg_inverse_table_target (m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:AlgebraicSafe m v)(k:K)
 (hRoot:evalPoly (FPoly v.R v.C m v.T) (m-1) k=0):
 TableTarget m v (inverseTable m v k):=
 ⟨_,_,_,(algebraic_reverse m hm v hn hs k hRoot).1,fun _ _=>rfl⟩
theorem alg_exact_target_table_iff (m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:AlgebraicSafe m v)
 (hLead:FPoly v.R v.C m v.T (m-1)≠0)(W:Table m K):
 TableTarget m v W↔∃k,evalPoly (FPoly v.R v.C m v.T) (m-1) k=0∧W=inverseTable m v k:=by
 constructor
 · rintro ⟨r,c,t,hT,hW⟩
   obtain ⟨hRoot,ht,hRC⟩:=algebraic_forward m hm v hn hs hLead r c t hT
   refine ⟨_,hRoot,?_⟩
   funext i j
   rw[hW i j]
   unfold inverseTable table
   conv => lhs;rw[ht,(hRC i.val i.isLt).1,(hRC j.val j.isLt).2]
 · rintro ⟨k,hk,rfl⟩;exact alg_inverse_table_target m hm v hn hs k hk
theorem alg_inverse_table_injective (m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:AlgebraicSafe m v)(k l:K)
 (hK:evalPoly (FPoly v.R v.C m v.T) (m-1) k=0)(hL:evalPoly (FPoly v.R v.C m v.T) (m-1) l=0)
 (hEq:inverseTable m v k=inverseTable m v l):k=l:=by
 let r:=inverseR v.R v.C k
 let c:=inverseC v.R v.C m k
 let t:=inverseT v.R v.C m k
 let R:=inverseR v.R v.C l
 let C:=inverseC v.R v.C m l
 let T:=inverseT v.R v.C m l
 obtain ⟨ht,ht1,hc,hMr,hSum,hTr,hKv⟩:=algebraic_inverse m (by omega) v hn hs k hK
 obtain ⟨hT,hT1,hC,hMR,hSumR,hTR,hLv⟩:=algebraic_inverse m (by omega) v hn hs l hL
 have htab:∀i j,i<m→j<m→table r c t i j=table R C T i j:=by
   intro i j hi hj
   exact congrFun (congrFun hEq ⟨i,hi⟩) ⟨j,hj⟩
 have h00:=htab 0 0 (by omega) (by omega)
 have h01:=htab 0 1 (by omega) (by omega)
 have h10:=htab 1 0 (by omega) (by omega)
 have h11:=htab 1 1 (by omega) (by omega)
 unfold table at h00 h01 h10 h11
 simp only [if_false,show ¬(1:Nat)<0 by omega,show (0:Nat)<1 by omega,if_true,Nat.lt_irrefl] at h00 h01 h10 h11
 have hr0:r 0≠0:=(hMr 0 (by omega)).1
 have hr1:r 1≠0:=(hMr 1 (by omega)).1
 have hc0:c 0≠0:=(hMr 0 (by omega)).2.1
 have hc1:c 1≠0:=(hMr 1 (by omega)).2.1
 have hR0:R 0≠0:=(hMR 0 (by omega)).1
 have hR1:R 1≠0:=(hMR 1 (by omega)).1
 have hC0:C 0≠0:=(hMR 0 (by omega)).2.1
 have hC1:C 1≠0:=(hMR 1 (by omega)).2.1
 have hcross1:r 0*c 0*(r 1*c 1)=R 0*C 0*(R 1*C 1):=by grind
 have hcross2:r 0*c 1*(r 1*c 0*t)=R 0*C 1*(R 1*C 0*T):=by grind
 have htEq:t=T:=by
   have h1:r 0*c 0*(r 1*c 1)≠0:=by grind
   have h2:(r 0*c 0*(r 1*c 1))*t=(r 0*c 0*(r 1*c 1))*T:=by grind
   grind
 have hR0Eq:r 0=R 0:=by
   have h1:=row_formula r c t m 0 (by omega)
   have h2:=row_formula R C T m 0 (by omega)
   change pre c m=1 at hc
   change pre C m=1 at hC
   rw[hc] at h1;rw[hC] at h2
   change rowSum r c t m 0=r 0*(1+(t-1)*0) at h1
   change rowSum R C T m 0=R 0*(1+(T-1)*0) at h2
   have h3:rowSum r c t m 0=v.R 0:=(hMr 0 (by omega)).2.2.1
   have h4:rowSum R C T m 0=v.R 0:=(hMR 0 (by omega)).2.2.1
   grind
 have hCEq:∀i,i<m→c i=C i:=by
   intro i hi
   have h:=htab 0 i (by omega) hi
   unfold table at h
   rw[if_neg (by omega)] at h
   grind
 have hREq:∀i,i<m→r i=R i:=by
   intro i hi
   have h:=htab i i hi hi
   unfold table at h
   rw[if_neg (by omega)] at h
   have h1:=hCEq i hi
   have h2:c i≠0:=(hMr i hi).2.1
   grind
 have hpr:=prefix_agree r R m hREq
 change kval r t m=k at hKv
 change kval R T m=l at hLv
 unfold kval at hKv hLv
 rw[htEq,hpr] at hKv
 exact hKv.symm.trans hLv
theorem alg_exact_table_count {l:Nat}(m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:AlgebraicSafe m v)
 (hCount:ExactCount m l v):
 ∃f:Fin l→Table m K,(∀i j,f i=f j→i=j)∧∀W,TableTarget m v W↔∃i,W=f i:=by
 obtain ⟨hD,roots,hRoots⟩:=hCount
 refine ⟨fun i=>inverseTable m v (roots i),?_,?_⟩
 · intro i j he
   apply hRoots.1
   exact alg_inverse_table_injective m hm v hn hs _ _ ((hRoots.2.1 _).mpr ⟨i,rfl⟩) ((hRoots.2.1 _).mpr ⟨j,rfl⟩) he
 · intro W
   rw[alg_exact_target_table_iff m hm v hn hs hD.2 W]
   constructor
   · rintro ⟨k,hk,hW⟩
     obtain ⟨i,hi⟩:=(hRoots.2.1 k).mp hk
     refine ⟨i,?_⟩
     change W=inverseTable m v (roots i)
     rw[←hi];exact hW
   · rintro ⟨i,rfl⟩;exact ⟨roots i,(hRoots.2.1 _).mpr ⟨i,rfl⟩,rfl⟩

end KenyonAlgebraicFiber
#print axioms KenyonAlgebraicFiber.alg_exact_table_count

namespace KenyonRimFiber
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Complete R118Gauge KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonIndependentTable KenyonNormalizedClassification KenyonRealTableFiber KenyonAlgebraicFiber
variable {K:Type} [Field K]
local instance:NatCast K:=Semiring.natCast
structure Rim (K:Type) where
 a:Nat→K
 b:Nat→K
 r:Nat→K
 c:Nat→K
def rimOfRoot (m:Nat)(v:Margins K)(k:K):Rim K:=
 ⟨fun _=>1,canonicalB m (inverseT v.R v.C m k),inverseR v.R v.C k,inverseC v.R v.C m k⟩
def RimTarget (m:Nat)(v:Margins K)(w:Rim K):Prop:=
 NonzeroRim w.a w.b w.r w.c m∧
 (∀i,i<m→normalizedRow w.a w.b w.r w.c m i=v.R i∧normalizedCol w.a w.b w.r w.c m i=v.C i)∧
 normalizedTriangular w.a w.b w.r w.c m=v.T
def SameGauge (m:Nat)(u w:Rim K):Prop:=GaugeEquivalent u.a u.b u.r u.c w.a w.b w.r w.c m
def rimTable (m:Nat)(w:Rim K):Table m K:=fun i j=>normalizedMatching w.a w.b w.r w.c m i.val j.val
theorem root_rim_target (m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:AlgebraicSafe m v)(k:K)
 (hRoot:evalPoly (FPoly v.R v.C m v.T) (m-1) k=0):
 RimTarget m v (rimOfRoot m v k)∧rimTable m (rimOfRoot m v k)=inverseTable m v k:=by
 let r:=inverseR v.R v.C k
 let c:=inverseC v.R v.C m k
 let t:=inverseT v.R v.C m k
 obtain ⟨ht,ht1,hc,hMr,hSum,hTri,hk⟩:=algebraic_inverse m (by omega) v hn hs k hRoot
 have he:∀i j,i<m→j<m→normalizedMatching (fun _=>1) (canonicalB m t) r c m i j=table r c t i j:=
   fun i j hi hj=>canonical_realizes_normalized_table r c m i j hi hj t hSum
 have hnon:NonzeroRim (fun _=>1) (canonicalB m t) r c m:=by
   constructor
   · intro i hi
     have hb:canonicalB m t i≠0:=by unfold canonicalB;split <;> grind
     exact ⟨by grind,hb,(hMr i hi).1,(hMr i hi).2.1⟩
   · rw[canonical_total r c m t,hSum];grind
 refine ⟨⟨hnon,?_,?_⟩,?_⟩
 · intro i hi
   have hr:normalizedRow (fun _=>1) (canonicalB m t) r c m i=rowSum r c t m i:=by
     unfold normalizedRow rowSum;apply sumOn_congr;intro j hj;exact he i j hi (List.mem_range.mp hj)
   have hc':normalizedCol (fun _=>1) (canonicalB m t) r c m i=colSum r c t m i:=by
     unfold normalizedCol colSum;apply sumOn_congr;intro j hj;exact he j i (List.mem_range.mp hj) hi
   exact ⟨hr.trans (hMr i hi).2.2.1,hc'.trans (hMr i hi).2.2.2⟩
 · have htri:normalizedTriangular (fun _=>1) (canonicalB m t) r c m=triangular r c t m:=by
     unfold normalizedTriangular triangular;apply sumOn_congr;intro i hi;apply sumOn_congr;intro j hj;rw[he i j (List.mem_range.mp hi) (List.mem_range.mp hj)]
   exact htri.trans hTri
 · funext i j;exact he i.val j.val i.isLt j.isLt
theorem rim_target_table_target (m:Nat)(hm:2≤m)(v:Margins K)(hs:AlgebraicSafe m v)(w:Rim K)(hw:RimTarget m v w):
 TableTarget m v (rimTable m w):=by
 obtain ⟨r,c,t,ht,hNZ,hEq,hN⟩:=every_rim_weight_table_is_canonical w.a w.b w.r w.c m (by omega)
   (fun i hi=>(hw.1.1 i hi).1) (fun i hi=>(hw.1.1 i hi).2.1) (fun i hi=>(hw.1.1 i hi).2.2.1) (fun i hi=>(hw.1.1 i hi).2.2.2) hw.1.2
 have hMr:∀i,i<m→rowSum r c t m i=v.R i∧colSum r c t m i=v.C i:=by
   intro i hi
   have hr:normalizedRow w.a w.b w.r w.c m i=rowSum r c t m i:=by
     unfold normalizedRow rowSum;apply sumOn_congr;intro j hj;exact hEq i j hi (List.mem_range.mp hj)
   have hc:normalizedCol w.a w.b w.r w.c m i=colSum r c t m i:=by
     unfold normalizedCol colSum;apply sumOn_congr;intro j hj;exact hEq j i (List.mem_range.mp hj) hi
   exact ⟨hr.symm.trans (hw.2.1 i hi).1,hc.symm.trans (hw.2.1 i hi).2⟩
 have hTri:triangular r c t m=v.T:=by
   have h:normalizedTriangular w.a w.b w.r w.c m=triangular r c t m:=by
     unfold normalizedTriangular triangular;apply sumOn_congr;intro i hi;apply sumOn_congr;intro j hj;rw[hEq i j (List.mem_range.mp hi) (List.mem_range.mp hj)]
   exact h.symm.trans hw.2.2
 have hR0:rowSum r c t m 0≠0:=by rw[(hMr 0 (by omega)).1];exact (hs.1 0 (by omega)).1
 have hC:=normalize_c_possible r c t m (by omega) hR0
 let R:=normalizedR r c m
 let C:=normalizedC c m
 have hEq':∀i j,i<m→j<m→table R C t i j=table r c t i j:=fun i j _ _=>normalized_weights_same_table r c t m hC i j
 have hTarget:=table_eq_marginals R C r c t t m hEq'
 refine ⟨R,C,t,⟨normalized_c_sum c m hC,ht,?_,hTarget.2.2.trans hTri⟩,?_⟩
 · intro i hi;exact ⟨(hTarget.1 i hi).trans (hMr i hi).1,(hTarget.2.1 i hi).trans (hMr i hi).2⟩
 · intro i j
   exact (hEq i.val j.val i.isLt j.isLt).trans (hEq' i.val j.val i.isLt j.isLt).symm
theorem roots_gauge_unique (m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:AlgebraicSafe m v)(k l:K)
 (hK:evalPoly (FPoly v.R v.C m v.T) (m-1) k=0)(hL:evalPoly (FPoly v.R v.C m v.T) (m-1) l=0):
 SameGauge m (rimOfRoot m v k) (rimOfRoot m v l)↔k=l:=by
 obtain ⟨hk,hkt⟩:=root_rim_target m hm v hn hs k hK
 obtain ⟨hl,hlt⟩:=root_rim_target m hm v hn hs l hL
 let a:=rimOfRoot m v k
 let b:=rimOfRoot m v l
 constructor
 · intro hg
   have hEq:∀i j,i<m→j<m→normalizedMatching a.a a.b a.r a.c m i j=normalizedMatching b.a b.b b.r b.c m i j:=
     (gauge_iff_same_table a.a a.b a.r a.c b.a b.b b.r b.c m hm hk.1 hl.1).mp hg
   have h:rimTable m a=rimTable m b:=by funext i j;exact hEq i.val j.val i.isLt j.isLt
   rw[hkt,hlt] at h
   exact alg_inverse_table_injective m hm v hn hs k l hK hL h
 · intro he;subst l
   exact (gauge_iff_same_table a.a a.b a.r a.c a.a a.b a.r a.c m hm hk.1 hk.1).mpr (fun _ _ _ _=>rfl)
theorem all_original_gauges (m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:AlgebraicSafe m v)
 (hLead:FPoly v.R v.C m v.T (m-1)≠0)(w:Rim K)(hw:RimTarget m v w):
 ∃k,evalPoly (FPoly v.R v.C m v.T) (m-1) k=0∧SameGauge m w (rimOfRoot m v k):=by
 obtain ⟨k,hk,hW⟩:=(alg_exact_target_table_iff m hm v hn hs hLead (rimTable m w)).mp (rim_target_table_target m hm v hs w hw)
 obtain ⟨hr,hR⟩:=root_rim_target m hm v hn hs k hk
 let a:=rimOfRoot m v k
 have hEq:rimTable m w=rimTable m a:=hW.trans hR.symm
 refine ⟨k,hk,(gauge_iff_same_table w.a w.b w.r w.c a.a a.b a.r a.c m hm hw.1 hr.1).mpr ?_⟩
 intro i j hi hj
 exact congrFun (congrFun hEq ⟨i,hi⟩) ⟨j,hj⟩
end KenyonRimFiber
#print axioms KenyonRimFiber.roots_gauge_unique
#print axioms KenyonRimFiber.all_original_gauges

namespace KenyonComplexGaugeBridge
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Complete R118Gauge KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonIndependentTable KenyonNormalizedClassification KenyonRealTableFiber KenyonAlgebraicFiber KenyonRimFiber KenyonComplexCompact KenyonComplexEmbedding KenyonComplexUniformBase KenyonComplexCounting KenyonFullComplexRootSpectrum
variable {K F:Type} [Field K] [Field F]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
def embedMargins (c:Coords K F)(v:Margins K):Margins F:=
 ⟨fun i=>embed c (v.R i),fun i=>embed c (v.C i),embed c v.T⟩
theorem embed_normalized (c:Coords K F)(m:Nat)(v:Margins K)(h:Normalized m v):Normalized m (embedMargins c v):=by
 refine ⟨?_,?_,?_⟩
 · change pre (fun i=>embed c (v.R i)) m=1
   rw[←inclusion_prefix _ (embedding c),h.1,embed_one]
 · change pre (fun i=>embed c (v.C i)) m=1
   rw[←inclusion_prefix _ (embedding c),h.2.1,embed_one]
 · intro i hi
   change embed c (v.R i)=0∧embed c (v.C i)=0
   rw[(h.2.2 i hi).1,(h.2.2 i hi).2,embed_zero]
   exact ⟨rfl,rfl⟩
theorem embed_poly_margin (c:Coords K F)(m:Nat)(v:Margins K):
 mapPoly c (FPoly v.R v.C m v.T)=FPoly (embedMargins c v).R (embedMargins c v).C m (embedMargins c v).T:=embed_FPoly c v.R v.C m v.T
theorem image_sub (c:Coords K F)(x y:F)(hx:IsRealImage (embed c) x)(hy:IsRealImage (embed c) y):IsRealImage (embed c) (x-y):=by
 obtain ⟨a,rfl⟩:=hx
 obtain ⟨b,rfl⟩:=hy
 exact ⟨a-b,inclusion_sub _ (embedding c) a b⟩
theorem image_delta (c:Coords K F)(v:Margins K)(i:Nat):
 IsRealImage (embed c) (delta (embedMargins c v).R (embedMargins c v).C i):=
 ⟨delta v.R v.C i,embed_delta c v.R v.C i⟩
theorem image_prefix (c:Coords K F)(a:Nat→F)(m:Nat)(h:∀i,i<m→IsRealImage (embed c) (a i)):
 IsRealImage (embed c) (pre a m):=by
 rw[prefix_range]
 exact real_image_sum _ (embedding c) (List.range m) a (fun i hi=>h i (List.mem_range.mp hi))
theorem root_real_table (c:Coords K F)(m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m (embedMargins c v))(hs:AlgebraicSafe m (embedMargins c v))(k:F)
 (hRoot:evalPoly (FPoly (embedMargins c v).R (embedMargins c v).C m (embedMargins c v).T) (m-1) k=0):
 IsRealImage (embed c) k↔IsRealTable (embed c) (inverseTable m (embedMargins c v) k):=by
 let u:=embedMargins c v
 let r:=inverseR u.R u.C k
 let d:=inverseC u.R u.C m k
 let t:=inverseT u.R u.C m k
 obtain ⟨ht,ht1,hc,hMr,hSum,hTri,hKv⟩:=algebraic_inverse m (by omega) u hn hs k hRoot
 constructor
 · intro hK
   obtain ⟨hP,hQ,hD⟩:=algebraic_root m (by omega) u hn hs k hRoot
   have hX:∀i,i≤m→IsRealImage (embed c) (inverseX u.R u.C k i):=by
     intro i;induction i with
     |zero=>intro _;exact real_image_one _ (embedding c)
     |succ i ih=>
       intro hi
       unfold inverseX
       apply real_image_div _ (embedding c)
       · exact real_image_mul _ (embedding c) _ _ (ih (by omega)) (image_sub c _ _ hK (image_delta c v (i+1)))
       · exact image_sub c _ _ (image_sub c _ _ hK (image_delta c v i)) ⟨v.R i,rfl⟩
   have hT:IsRealImage (embed c) t:=by
     unfold t
     rw[←inverseX_product u.R u.C k m hQ]
     exact hX m (by omega)
   have hR:∀i,i<m→IsRealImage (embed c) (r i):=by
     intro i hi;unfold r inverseR
     exact real_image_div _ (embedding c) _ _ ⟨v.R i,rfl⟩ (hX i (by omega))
   have hC:∀i,i<m→IsRealImage (embed c) (d i):=by
     intro i hi;unfold d inverseC
     exact real_image_div _ (embedding c) _ _ (image_sub c _ _ (hX (i+1) (by omega)) (hX i (by omega)))
       (image_sub c _ _ hT (real_image_one _ (embedding c)))
   intro i j
   exact real_parameter_table _ (embedding c) r d t m hR hC hT i.val j.val i.isLt j.isLt
 · intro hW
   have htable:∀i j,i<m→j<m→IsRealImage (embed c) (table r d t i j):=fun i j hi hj=>hW ⟨i,hi⟩ ⟨j,hj⟩
   have hT:IsRealImage (embed c) t:=(real_image_table_parameter _ (embedding c) r d t m hm
       (fun i hi=>(hMr i hi).1) (fun i hi=>(hMr i hi).2.1) ht htable).1
   have hR0:r 0=u.R 0:=by
     have h:=row_formula r d t m 0 (by omega)
     change pre d m=1 at hc
     rw[hc] at h
     change rowSum r d t m 0=r 0*(1+(t-1)*0) at h
     have h1:rowSum r d t m 0=u.R 0:=(hMr 0 (by omega)).2.2.1
     grind
   have hr0:IsRealImage (embed c) (r 0):=by rw[hR0];exact ⟨v.R 0,rfl⟩
   have hR0ne:r 0≠0:=(hMr 0 (by omega)).1
   have hC:∀i,i<m→IsRealImage (embed c) (d i):=by
     intro i hi
     have hEq:table r d t 0 i/r 0=d i:=by unfold table;rw[if_neg (by omega)];grind
     rw[←hEq]
     exact real_image_div _ (embedding c) _ _ (htable 0 i (by omega) hi) hr0
   have hR:∀i,i<m→IsRealImage (embed c) (r i):=by
     intro i hi
     have hne:d i≠0:=(hMr i hi).2.1
     have hEq:table r d t i i/d i=r i:=by unfold table;rw[if_neg (by omega)];grind
     rw[←hEq]
     exact real_image_div _ (embedding c) _ _ (htable i i hi hi) (hC i hi)
   change kval r t m=k at hKv
   rw[←hKv]
   unfold kval
   exact real_image_div _ (embedding c) _ _ (real_image_mul _ (embedding c) _ _ hT (image_prefix c r m hR))
     (image_sub c _ _ hT (real_image_one _ (embedding c)))
theorem root_real_gauge (c:Coords K F)(m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m (embedMargins c v))(hs:AlgebraicSafe m (embedMargins c v))(k:F)
 (hRoot:evalPoly (FPoly (embedMargins c v).R (embedMargins c v).C m (embedMargins c v).T) (m-1) k=0):
 let w:=rimOfRoot m (embedMargins c v) k
 IsRealImage (embed c) k↔RealGaugeClass (embed c) w.a w.b w.r w.c m:=by
 let w:=rimOfRoot m (embedMargins c v) k
 obtain ⟨hT,hW⟩:=root_rim_target m hm (embedMargins c v) hn hs k hRoot
 rw[root_real_table c m hm v hn hs k hRoot,←hW]
 constructor
 · intro h
   apply (normalized_table_real_iff_real_gauge _ (embedding c) w.a w.b w.r w.c m hm hT.1).mp
   intro i j hi hj
   exact h ⟨i,hi⟩ ⟨j,hj⟩
 · intro h
   have he:=(normalized_table_real_iff_real_gauge _ (embedding c) w.a w.b w.r w.c m hm hT.1).mpr h
   intro i j
   exact he i.val j.val i.isLt j.isLt
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem embed_chart_safe (c:Coords K F)(m:Nat)(v:Margins K)(hs:ChartSafe m v):
 AlgebraicSafe m (embedMargins c v):=by
 refine ⟨?_,?_,?_,?_⟩
 · intro i hi
   exact ⟨embed_nonzero c _ (by have h:=(hs.1 i hi).1;grind),embed_nonzero c _ (by have h:=(hs.1 i hi).2;grind)⟩
 · intro i j hi hj
   change delta (fun k=>embed c (v.R k)) (fun k=>embed c (v.C k)) (i+1)≠delta (fun k=>embed c (v.R k)) (fun k=>embed c (v.C k)) j+embed c (v.R j)
   rw[←embed_delta c v.R v.C (i+1),←embed_delta c v.R v.C j,←embed_add]
   intro h
   have he:=embed_inj c _ _ h
   have ht:=hs.2.1 i j hi hj
   grind
 · intro i hi
   change embed c v.T+delta (fun k=>embed c (v.R k)) (fun k=>embed c (v.C k)) (i+1)≠0
   rw[←embed_delta c v.R v.C (i+1),←embed_add]
   exact embed_nonzero c _ (by have h:=hs.2.2.1 i hi;grind)
 · intro i hi
   change embed c v.T+delta (fun k=>embed c (v.R k)) (fun k=>embed c (v.C k)) i+embed c (v.R i)≠1
   rw[←embed_delta c v.R v.C i,←embed_add,←embed_add,←embed_one c]
   intro h
   have he:=embed_inj c _ _ h
   have ht:=hs.2.2.2 i hi
   grind
end KenyonComplexGaugeBridge
#print axioms KenyonComplexGaugeBridge.root_real_gauge
#print axioms KenyonComplexGaugeBridge.embed_chart_safe

namespace KenyonFullGaugeSpectrum
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Complete R118Gauge KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonIndependentTable KenyonNormalizedClassification KenyonRealTableFiber KenyonAlgebraicFiber KenyonRimFiber KenyonComplexCompact KenyonComplexEmbedding KenyonComplexUniformBase KenyonComplexCounting KenyonFullComplexRootSpectrum KenyonComplexGaugeBridge
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
def RealRimGauge (c:Coords K F)(m:Nat)(w:Rim F):Prop:=RealGaugeClass (embed c) w.a w.b w.r w.c m
theorem full_open_gauge_spectrum (sup:SupExists (K:=K))(c:Coords K F)(splitter:SplitAll F)(m s:Nat)(hm:2*s+2≤m):
 ∃u:Margins K,Normalized m u∧(∀i,i<m→0<u.R i∧u.R i=u.C i∧u.T<1-u.R i)∧0<u.T∧
 ∃e:K,0<e∧∀v:Margins K,Normalized m v→MarginClose m u v e→
 ∃xs:List F,xs.Nodup∧xs.length=m-1∧
 (∀k,k∈xs→RimTarget m (embedMargins c v) (rimOfRoot m (embedMargins c v) k))∧
 (∀k l,k∈xs→l∈xs→(SameGauge m (rimOfRoot m (embedMargins c v) k) (rimOfRoot m (embedMargins c v) l)↔k=l))∧
 (∀w:Rim F,RimTarget m (embedMargins c v) w→∃k,k∈xs∧SameGauge m w (rimOfRoot m (embedMargins c v) k))∧
 (open Classical in (xs.filter (fun k=>decide (RealRimGauge c m (rimOfRoot m (embedMargins c v) k)))).length=m-1-2*s)∧
 (open Classical in (xs.filter (fun k=>decide (¬RealRimGauge c m (rimOfRoot m (embedMargins c v) k)))).length=2*s):=by
 classical
 obtain ⟨u,hn,hU,ht,e,he,hNear⟩:=full_open_complex_root_spectrum sup c splitter m s hm
 refine ⟨u,hn,hU,ht,e,he,?_⟩
 intro v hv hclose
 obtain ⟨hCount,hSafe,hSimple,xs,hnd,hlen,hMem,hReal,hNon⟩:=hNear v hv hclose
 let V:=embedMargins c v
 have hNorm:Normalized m V:=embed_normalized c m v hv
 have hAlgebraic:AlgebraicSafe m V:=embed_chart_safe c m v hSafe
 have hLead:FPoly V.R V.C m V.T (m-1)≠0:=by
   change FPoly (embedMargins c v).R (embedMargins c v).C m (embedMargins c v).T (m-1)≠0
   rw[←embed_poly_margin c m v]
   exact (map_exact_degree c _ _ hCount.1).2
 have hRoots:∀k,evalPoly (FPoly V.R V.C m V.T) (m-1) k=0↔k∈xs:=by
   intro k
   change evalPoly (FPoly (embedMargins c v).R (embedMargins c v).C m (embedMargins c v).T) (m-1) k=0↔k∈xs
   rw[←embed_poly_margin c m v]
   exact hMem k
 have hRim:∀k,k∈xs→RimTarget m V (rimOfRoot m V k):=
   fun k h=>(root_rim_target m (by omega) V hNorm hAlgebraic k ((hRoots k).mpr h)).1
 have hGauge:∀k,k∈xs→(RealRimGauge c m (rimOfRoot m V k)↔IsRealImage (embed c) k):=by
   intro k hk
   exact (root_real_gauge c m (by omega) v hNorm hAlgebraic k ((hRoots k).mpr hk)).symm
 refine ⟨xs,hnd,hlen,hRim,?_,?_,?_,?_⟩
 · intro k l hk hl;exact roots_gauge_unique m (by omega) V hNorm hAlgebraic k l ((hRoots k).mpr hk) ((hRoots l).mpr hl)
 · intro w hw
   obtain ⟨k,hk,hg⟩:=all_original_gauges m (by omega) V hNorm hAlgebraic hLead w hw
   exact ⟨k,(hRoots k).mp hk,hg⟩
 · have heq:xs.filter (fun k=>decide (RealRimGauge c m (rimOfRoot m V k)))=
       xs.filter (fun k=>decide (IsRealImage (embed c) k)):=by
     apply List.filter_congr
     intro k hk;rw[hGauge k hk]
   rw[heq];exact hReal
 · have heq:xs.filter (fun k=>decide (¬RealRimGauge c m (rimOfRoot m V k)))=
       xs.filter (fun k=>decide (¬IsRealImage (embed c) k)):=by
     apply List.filter_congr
     intro k hk;rw[hGauge k hk]
   rw[heq];exact hNon
end KenyonFullGaugeSpectrum
#print axioms KenyonFullGaugeSpectrum.full_open_gauge_spectrum

