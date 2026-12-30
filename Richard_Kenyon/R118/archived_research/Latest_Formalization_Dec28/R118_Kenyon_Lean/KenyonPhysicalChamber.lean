import KenyonFreeCoordinates
namespace KenyonPhysicalChamber
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Gauge KenyonPolynomialBridge KenyonMarginChamber KenyonChartValidity KenyonRimFiber KenyonComplexCompact KenyonComplexEmbedding KenyonComplexUniformBase KenyonComplexGaugeBridge KenyonFullGaugeSpectrum KenyonPositivePhysicalGauge KenyonRimCoordinateEmbedding KenyonCompleteComplexGauge KenyonEdgeCoordinates KenyonEdgePhysical KenyonFreeCoordinates
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def embedEdges (c:Coords K F)(E:EdgeData K):EdgeData F:=
 ⟨fun i=>embed c (E.A i),fun i=>embed c (E.B i),fun i=>embed c (E.R i),fun i=>embed c (E.C i)⟩
theorem encode_embed (c:Coords K F)(m:Nat)(v:Margins K):
 encode m (embedMargins c v)=embedEdges c (encode m v):=by
 let X:=encode m (embedMargins c v)
 let Y:=embedEdges c (encode m v)
 have hA:X.A=Y.A:=by
   funext i
   change (if i<m then 1-embed c (v.R i)-embed c v.T-delta (fun j=>embed c (v.R j)) (fun j=>embed c (v.C j)) i else 0)=
     embed c (if i<m then 1-v.R i-v.T-delta v.R v.C i else 0)
   by_cases hi:i<m
   · rw[if_pos hi,if_pos hi,inclusion_sub _ (embedding c),inclusion_sub _ (embedding c),inclusion_sub _ (embedding c),embed_one,embed_delta]
   · rw[if_neg hi,if_neg hi,embed_zero]
 have hB:X.B=Y.B:=by
   funext i
   change (if i<m then embed c v.T+delta (fun j=>embed c (v.R j)) (fun j=>embed c (v.C j)) (i+1) else 0)=
     embed c (if i<m then v.T+delta v.R v.C (i+1) else 0)
   by_cases hi:i<m
   · rw[if_pos hi,if_pos hi,embed_add,embed_delta]
   · rw[if_neg hi,if_neg hi,embed_zero]
 have hR:X.R=Y.R:=rfl
 have hC:X.C=Y.C:=rfl
 have ext:∀x y:EdgeData F,x.A=y.A→x.B=y.B→x.R=y.R→x.C=y.C→x=y:=by intro x y ha hb hr hc;cases x;cases y;simp_all
 exact ext X Y hA hB hR hC
def rootRim (c:Coords K F)(m:Nat)(E:EdgeData K)(k:F):Rim F:=
 rimOfRoot m (embedMargins c (decode m E)) k
def edgePositiveClass (c:Coords K F)(m:Nat)(E:EdgeData K)(k:F):Prop:=
 ∃w:Rim K,EdgeTarget m E w∧KenyonPositivePhysicalGauge.PositiveRim m w∧SameGauge m (embedRim c w) (rootRim c m E k)
theorem full_open_physical_chamber (sup:SupExists (K:=K))(c:Coords K F)(m s:Nat)(hm:2*s+2≤m):
 ∃E0:EdgeData K,VertexNormalized m E0∧EdgePositive m E0∧∃e:K,0<e∧
 ∀E:EdgeData K,VertexNormalized m E→EdgeClose m E0 E e→
 EdgePositive m E∧
 (∃w:Rim K,EdgeTarget m E w∧KenyonPositivePhysicalGauge.PositiveRim m w∧
    ∀w',EdgeTarget m E w'→KenyonPositivePhysicalGauge.PositiveRim m w'→SameGauge m w w')∧
 ∃xs:List F,xs.Nodup∧xs.length=m-1∧
 (∀k,k∈xs→EdgeTarget m (embedEdges c E) (rootRim c m E k))∧
 (∀k l,k∈xs→l∈xs→(SameGauge m (rootRim c m E k) (rootRim c m E l)↔k=l))∧
 (∀w:Rim F,EdgeTarget m (embedEdges c E) w→∃k,k∈xs∧SameGauge m w (rootRim c m E k))∧
 (open Classical in (xs.filter (fun k=>decide (RealRimGauge c m (rootRim c m E k)))).length=m-1-2*s)∧
 (open Classical in (xs.filter (fun k=>decide (¬RealRimGauge c m (rootRim c m E k)))).length=2*s)∧
 (∃k,k∈xs∧RealRimGauge c m (rootRim c m E k)∧
   ∀l,l∈xs→(edgePositiveClass c m E l↔l=k)):=by
 classical
 obtain ⟨u,hn,hU,ht,e,he,hNear⟩:=full_open_gauge_spectrum_complete sup c m s hm
 let E0:=encode m u
 have h0:MarginClose m u u e:=by
   refine ⟨?_,?_⟩
   · unfold Bound;grind
   · intro i hi;unfold Bound;grind
 have hP:EdgePositive m E0:=encode_positive m u (hNear u hn h0).2.1
 refine ⟨E0,encode_vertex m (by omega) u hn,hP,e,he,?_⟩
 intro E hE hclose
 let v:=decode m E
 have hv:Normalized m v:=decode_normalized m E hE
 have hc:=decode_close m (by omega) E0 E e hclose
 unfold E0 at hc
 rw[decode_encode m (by omega) u hn] at hc
 have hV:MarginClose m u v e:=hc
 have hEncode:encode m v=E:=encode_decode m (by omega) E hE
 let V:=embedMargins c v
 have hNV:Normalized m V:=embed_normalized c m v hv
 have hCE:encode m V=embedEdges c E:=by unfold V;rw[encode_embed,hEncode]
 have hRE:∀w:Rim K,EdgeTarget m E w↔RimTarget m v w:=by
   intro w
   rw[←hEncode]
   exact edge_target_iff m (by omega) v hv w
 have hFE:∀w:Rim F,EdgeTarget m (embedEdges c E) w↔RimTarget m V w:=by
   intro w
   rw[←hCE]
   exact edge_target_iff m (by omega) V hNV w
 obtain ⟨hCount,hSafe,hSimple,hPos,xs,hnd,hlen,hMem,hRim,hDistinct,hAll,hReal,hNon,hUnique⟩:=hNear v hv hV
 have hPosE:EdgePositive m E:=by rw[←hEncode];exact encode_positive m v hSafe
 obtain ⟨w,hw,hp,hU⟩:=hPos
 refine ⟨hPosE,⟨w,(hRE w).mpr hw,hp,fun w' hw' hp'=>hU w' ((hRE w').mp hw') hp'⟩,
   xs,hnd,hlen,?_,hDistinct,?_,hReal,hNon,?_⟩
 · intro k hk
   exact (hFE _).mpr (hRim k hk)
 · intro w hw
   exact hAll w ((hFE w).mp hw)
 · obtain ⟨k,hk,hr,hkUnique⟩:=hUnique
   refine ⟨k,hk,hr,?_⟩
   intro l hl
   rw[←hkUnique l hl]
   constructor
   · rintro ⟨w,hw,hp,hg⟩
     exact ⟨w,(hRE w).mp hw,hp,hg⟩
   · rintro ⟨w,hw,hp,hg⟩
     exact ⟨w,(hRE w).mpr hw,hp,hg⟩
end KenyonPhysicalChamber
#print axioms KenyonPhysicalChamber.encode_embed
#print axioms KenyonPhysicalChamber.full_open_physical_chamber

