import KenyonFTASplit
namespace KenyonCompleteComplexGauge
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Complete R118Gauge KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonIndependentTable KenyonNormalizedClassification KenyonRealTableFiber KenyonAlgebraicFiber KenyonRimFiber KenyonComplexCompact KenyonComplexEmbedding KenyonComplexUniformBase KenyonComplexCounting KenyonFullComplexRootSpectrum KenyonComplexGaugeBridge KenyonFullGaugeSpectrum KenyonPositivePhysicalGauge KenyonPositiveRimUniqueness KenyonRimCoordinateEmbedding KenyonPositiveComplexClass KenyonFTASplit
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K:=Semiring.natCast
local instance : NatCast F:=Semiring.natCast
theorem full_open_gauge_spectrum_complete (sup:SupExists (K:=K))(c:Coords K F)(m s:Nat)(hm:2*s+2≤m):
 ∃u:Margins K,Normalized m u∧(∀i,i<m→0<u.R i∧u.R i=u.C i∧u.T<1-u.R i)∧0<u.T∧
 ∃e:K,0<e∧∀v:Margins K,Normalized m v→MarginClose m u v e→
 ExactCount m (m-1-2*s) v∧ChartSafe m v∧AllComplexSimple c (FPoly v.R v.C m v.T) (m-1)∧
 (∃w:Rim K,RimTarget m v w∧KenyonPositivePhysicalGauge.PositiveRim m w∧∀w',RimTarget m v w'→KenyonPositivePhysicalGauge.PositiveRim m w'→SameGauge m w w')∧
 ∃xs:List F,xs.Nodup∧xs.length=m-1∧
 (∀k,evalPoly (mapPoly c (FPoly v.R v.C m v.T)) (m-1) k=0↔k∈xs)∧
 (∀k,k∈xs→RimTarget m (embedMargins c v) (rimOfRoot m (embedMargins c v) k))∧
 (∀k l,k∈xs→l∈xs→(SameGauge m (rimOfRoot m (embedMargins c v) k) (rimOfRoot m (embedMargins c v) l)↔k=l))∧
 (∀w:Rim F,RimTarget m (embedMargins c v) w→∃k,k∈xs∧SameGauge m w (rimOfRoot m (embedMargins c v) k))∧
 (open Classical in (xs.filter (fun k=>decide (RealRimGauge c m (rimOfRoot m (embedMargins c v) k)))).length=m-1-2*s)∧
 (open Classical in (xs.filter (fun k=>decide (¬RealRimGauge c m (rimOfRoot m (embedMargins c v) k)))).length=2*s)∧
 (∃k,k∈xs∧RealRimGauge c m (rimOfRoot m (embedMargins c v) k)∧
  ∀l,l∈xs→((∃w:Rim K,RimTarget m v w∧KenyonPositivePhysicalGauge.PositiveRim m w∧
    SameGauge m (embedRim c w) (rimOfRoot m (embedMargins c v) l))↔l=k)):=by
 classical
 obtain ⟨u,hn,hU,ht,e,he,hNear⟩:=full_open_complex_root_spectrum sup c (split_all_from_complete sup c) m s hm
 refine ⟨u,hn,hU,ht,e,he,?_⟩
 intro v hv hclose
 obtain ⟨hCount,hSafe,hSimple,xs,hnd,hlen,hMem,hReal,hNon⟩:=hNear v hv hclose
 obtain ⟨w,hw,hp⟩:=KenyonPositivePhysicalGauge.positive_rim_target sup m (by omega) v hv hSafe hCount.1.2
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
 have hDistinct:∀k l,k∈xs→l∈xs→(SameGauge m (rimOfRoot m V k) (rimOfRoot m V l)↔k=l):=by
   intro k l hk hl
   exact roots_gauge_unique m (by omega) V hNorm hAlgebraic k l ((hRoots k).mpr hk) ((hRoots l).mpr hl)
 have hAll:∀w:Rim F,RimTarget m V w→∃k,k∈xs∧SameGauge m w (rimOfRoot m V k):=by
   intro w hw
   obtain ⟨k,hk,hg⟩:=all_original_gauges m (by omega) V hNorm hAlgebraic hLead w hw
   exact ⟨k,(hRoots k).mp hk,hg⟩
 refine ⟨hCount,hSafe,hSimple,⟨w,hw,hp,fun w' hw' hp'=>KenyonPositiveRimUniqueness.positive_original_gauge_unique sup m (by omega) v w w' hw hw' hp hp'⟩,
    xs,hnd,hlen,hMem,hRim,hDistinct,hAll,?_,?_,?_⟩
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
 · exact positive_class_unique sup c m (by omega) v xs w hw hp hRim hDistinct hAll
end KenyonCompleteComplexGauge
#print axioms KenyonCompleteComplexGauge.full_open_gauge_spectrum_complete

