import KenyonPositiveGaugeUniqueness
namespace KenyonRimCoordinateEmbedding
open Lean.Grind R04PauliOperator R45ConvexHull R118Elimination R118Degree R118RootCount R118Complete R118Gauge KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonRealTableFiber KenyonRimFiber KenyonComplexCompact KenyonComplexEmbedding KenyonComplexGaugeBridge
variable {K F:Type} [Field K] [Field F]
def embedRim (c:Coords K F)(w:Rim K):Rim F:=⟨embed c ∘ w.a,embed c ∘ w.b,embed c ∘ w.r,embed c ∘ w.c⟩
theorem embed_prefix_prod (c:Coords K F)(f:Nat→K)(m:Nat):embed c (productPrefix f m)=productPrefix (fun i=>embed c (f i)) m:=by
 induction m with
 |zero=>exact embed_one c
 |succ m ih=>simp only [productPrefix];rw[embed_mul,ih]
theorem embed_choose (c:Coords K F)(b:Bool)(x:K):embed c (chooseFactor b x)=chooseFactor b (embed c x):=by
 cases b <;> simp [chooseFactor,embed_one]
theorem embed_matching (c:Coords K F)(w:Rim K)(m i j:Nat):
 embed c (matchingWeight w.a w.b w.r w.c m i j)=matchingWeight (embedRim c w).a (embedRim c w).b (embedRim c w).r (embedRim c w).c m i j:=by
 unfold matchingWeight embedRim
 rw[embed_mul,embed_mul,embed_prefix_prod]
 simp only [Function.comp_apply]
 congr 1
 apply prefix_product_congr
 intro s hs
 rw[embed_mul,embed_choose,embed_choose]
theorem embed_sumOn (c:Coords K F)(l:List Nat)(f:Nat→K):
 embed c (sumOn l f)=sumOn l (fun i=>embed c (f i)):=by
 induction l with
 |nil=>exact embed_zero c
 |cons i l ih=>simp only [sumOn];rw[embed_add,ih]
theorem embed_total (c:Coords K F)(w:Rim K)(m:Nat):
 embed c (matchingTotal w.a w.b w.r w.c m)=matchingTotal (embedRim c w).a (embedRim c w).b (embedRim c w).r (embedRim c w).c m:=by
 unfold matchingTotal
 rw[embed_sumOn]
 apply sumOn_congr
 intro i hi
 rw[embed_sumOn]
 apply sumOn_congr
 intro j hj
 exact embed_matching c w m i j
theorem embed_normalized_matching (c:Coords K F)(w:Rim K)(m i j:Nat):
 embed c (normalizedMatching w.a w.b w.r w.c m i j)=normalizedMatching (embedRim c w).a (embedRim c w).b (embedRim c w).r (embedRim c w).c m i j:=by
 unfold normalizedMatching
 rw[embed_div,embed_matching,embed_total]
theorem embed_nonzero (c:Coords K F)(x:K)(hx:x≠0):embed c x≠0:=by
 intro h;rw[←embed_zero c] at h;exact hx (embed_inj c _ _ h)
theorem embed_rim_target (c:Coords K F)(w:Rim K)(m:Nat)(v:Margins K)(hw:RimTarget m v w):
 RimTarget m (embedMargins c v) (embedRim c w):=by
 constructor
 · constructor
   · intro i hi
     obtain ⟨ha,hb,hr,hc⟩:=hw.1.1 i hi
     exact ⟨embed_nonzero c _ ha,embed_nonzero c _ hb,embed_nonzero c _ hr,embed_nonzero c _ hc⟩
   · rw[←embed_total]
     exact embed_nonzero c _ hw.1.2
 · constructor
   · intro i hi
     constructor
     · change normalizedRow _ _ _ _ _ _=embed c (v.R i)
       rw[←(hw.2.1 i hi).1]
       unfold normalizedRow
       rw[embed_sumOn]
       apply sumOn_congr
       intro j hj
       exact (embed_normalized_matching c w m i j).symm
     · change normalizedCol _ _ _ _ _ _=embed c (v.C i)
       rw[←(hw.2.1 i hi).2]
       unfold normalizedCol
       rw[embed_sumOn]
       apply sumOn_congr
       intro j hj
       exact (embed_normalized_matching c w m j i).symm
   · change normalizedTriangular _ _ _ _ _=embed c v.T
     rw[←hw.2.2]
     unfold normalizedTriangular
     rw[embed_sumOn]
     apply sumOn_congr
     intro i hi
     rw[embed_sumOn]
     apply sumOn_congr
     intro j hj
     split
     · exact (embed_normalized_matching c w m i j).symm
     · exact (embed_zero c).symm
end KenyonRimCoordinateEmbedding
#print axioms KenyonRimCoordinateEmbedding.embed_rim_target

namespace KenyonPositiveComplexClass
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Complete R118Gauge KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonIndependentTable KenyonNormalizedClassification KenyonRealTableFiber KenyonAlgebraicFiber KenyonRimFiber KenyonComplexCompact KenyonComplexEmbedding KenyonComplexUniformBase KenyonComplexCounting KenyonFullComplexRootSpectrum KenyonComplexGaugeBridge KenyonFullGaugeSpectrum KenyonPositivePhysicalGauge KenyonPositiveRimUniqueness KenyonRimCoordinateEmbedding
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem positive_class_unique (sup:SupExists (K:=K))(c:Coords K F)(m:Nat)(hm:2≤m)(v:Margins K)(xs:List F)
 (w:Rim K)(hw:RimTarget m v w)(hp:KenyonPositivePhysicalGauge.PositiveRim m w)
 (hRim:∀k,k∈xs→RimTarget m (embedMargins c v) (rimOfRoot m (embedMargins c v) k))
 (hDistinct:∀k l,k∈xs→l∈xs→(SameGauge m (rimOfRoot m (embedMargins c v) k) (rimOfRoot m (embedMargins c v) l)↔k=l))
 (hAll:∀u:Rim F,RimTarget m (embedMargins c v) u→∃k,k∈xs∧SameGauge m u (rimOfRoot m (embedMargins c v) k)):
 ∃k,k∈xs∧RealRimGauge c m (rimOfRoot m (embedMargins c v) k)∧
 (∀l,l∈xs→((∃u:Rim K,RimTarget m v u∧KenyonPositivePhysicalGauge.PositiveRim m u∧SameGauge m (embedRim c u) (rimOfRoot m (embedMargins c v) l))↔l=k)):=by
 let W:=embedRim c w
 let V:=embedMargins c v
 have hW:RimTarget m V W:=embed_rim_target c w m v hw
 obtain ⟨k,hk,hg⟩:=hAll W hW
 let a:=rimOfRoot m V k
 have ha:=hRim k hk
 have he:∀i j,i<m→j<m→normalizedMatching W.a W.b W.r W.c m i j=normalizedMatching a.a a.b a.r a.c m i j:=
   (gauge_iff_same_table W.a W.b W.r W.c a.a a.b a.r a.c m hm hW.1 ha.1).mp hg
 have hReal:RealRimGauge c m a:=by
   refine ⟨W.a,W.b,W.r,W.c,hW.1,?_,?_⟩
   · intro i hi
     exact ⟨⟨w.a i,rfl⟩,⟨w.b i,rfl⟩,⟨w.r i,rfl⟩,⟨w.c i,rfl⟩⟩
   · exact (gauge_iff_same_table a.a a.b a.r a.c W.a W.b W.r W.c m hm ha.1 hW.1).mpr (fun i j hi hj=>(he i j hi hj).symm)
 refine ⟨k,hk,hReal,?_⟩
 intro l hl
 constructor
 · rintro ⟨u,hu,hpu,hgu⟩
   let U:=embedRim c u
   let b:=rimOfRoot m V l
   have hU:RimTarget m V U:=embed_rim_target c u m v hu
   have hb:=hRim l hl
   have heU:∀i j,i<m→j<m→normalizedMatching U.a U.b U.r U.c m i j=normalizedMatching b.a b.b b.r b.c m i j:=
      (gauge_iff_same_table U.a U.b U.r U.c b.a b.b b.r b.c m hm hU.1 hb.1).mp hgu
   have hUW:=KenyonPositiveRimUniqueness.positive_original_gauge_unique sup m hm v u w hu hw hpu hp
   have hEq:∀i j,i<m→j<m→normalizedMatching u.a u.b u.r u.c m i j=normalizedMatching w.a w.b w.r w.c m i j:=
      (gauge_iff_same_table u.a u.b u.r u.c w.a w.b w.r w.c m hm hu.1 hw.1).mp hUW
   apply (hDistinct l k hl hk).mp
   apply (gauge_iff_same_table b.a b.b b.r b.c a.a a.b a.r a.c m hm hb.1 ha.1).mpr
   intro i j hi hj
   rw[←heU i j hi hj,←he i j hi hj]
   exact (embed_normalized_matching c u m i j).symm.trans ((congrArg (embed c) (hEq i j hi hj)).trans (embed_normalized_matching c w m i j))
 · intro h;subst l;exact ⟨w,hw,hp,hg⟩
end KenyonPositiveComplexClass
#print axioms KenyonPositiveComplexClass.positive_class_unique
