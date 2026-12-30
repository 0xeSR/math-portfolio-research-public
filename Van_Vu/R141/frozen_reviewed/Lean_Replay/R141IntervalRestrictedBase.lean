import R141ActualWeightedStep
namespace R141IntervalRestrictedBase
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedDyadic R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible R141IntervalBase
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem interval_weighted_caps_restricted (sup:SupExists (K:=K)){m:Nat}(P Q:Volume K K)(VV:VerticalVolume P)(VQ:VerticalVolume Q)(MC:MonotoneVolume P)
 (D part:Fin m→K→Prop)(hD:∀i,P.valid (indicator (D i)))(hPart:∀i,Q.valid (indicator (part i)))
 (hDis:∀i j t,i≠j→part i t→¬part j t)
 (a b s c0 c1 l:K)(hs:0<s)(hc0:0<c0)(hc1:0<c1)(hl:0<l)
 (hVol:∀i,l*s≤vol Q (part i))
 (hPartSupport:∀i t,part i t→Interval a (a+c0*s) t∨Interval (b-c0*s) b t)
 (hSupport:∀i t,D i t→nearDistance a b t≤c1*s)
 (hW:P.valid (intervalWeight sup a b s))
 (hLeft:P.valid (endWeight sup 1 a (c1*s) s))(hRight:P.valid (endWeight sup (-1) b (c1*s) s))
 (hBinsL:∀j,P.valid (indicator (endBin 1 a (c1*s) j)))(hBinsR:∀j,P.valid (indicator (endBin (-1) b (c1*s) j))):
 energy P (intervalWeight sup a b s) (countSet D)≤
 16*c0*l⁻¹*c1*posRoot sup 4 c1⁻¹*(m:K)*s:=by
 let L:=c1*s
 let B:=2*c0*l⁻¹
 let w:=intervalWeight sup a b s
 let f:=endWeight sup 1 a L s
 let g:=endWeight sup (-1) b L s
 let N:=countSet (K:=K) D
 have hL:0<L:=OrderedRing.mul_pos hc1 hs
 have hB:0<B:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr hl)
 have hm:0≤(m:K):=R141AdmissibleCoupling.nat_nonneg m
 have hNbound:(m:K)≤B:=interval_part_count Q VQ part hPart hDis a b s c0 l hs hc0 hl hVol hPartSupport
 have hNv:P.valid N:=finite_sum_valid P.toDomain _ hD
 have hN:∀t,0≤N t∧N t≤(m:K):=by
   intro t
   unfold N countSet
   have hLow:=R141Packing.sum_le (fun _:Fin m=>(0:K)) (fun i=>indicator (D i) t) (fun i=>ind_pos _ _)
   rw[sum_zero] at hLow
   have hUp:=R141Packing.sum_le (fun i=>indicator (K:=K) (D i) t) (fun _=>1) (by
     intro i
     classical
     by_cases h:D i t
     · rw[ind_eq_one _ _ h];grind
     · rw[ind_eq_zero _ _ h];grind)
   rw[sum_const] at hUp
   exact ⟨hLow,by grind⟩
 have hPoint:∀t,w t*(N t*N t)≤B*(m:K)*(f t+g t):=by
   intro t
   have hn:=hN t
   have hW0:=interval_weight_nonneg sup a b s hs t
   have hf0:=end_weight_nonneg sup 1 a L s hs t
   have hg0:=end_weight_nonneg sup (-1) b L s hs t
   by_cases h:N t=0
   · rw[h]
     have hP:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤B by grind) hm) (show 0≤f t+g t by grind)
     grind
   · have hAny:∃i,D i t:=by
       apply Classical.byContradiction
       intro hh
       have hzero:=count_zero (K:=K) D t (fun i hi=>hh ⟨i,hi⟩)
       exact h hzero
     obtain ⟨i,hi⟩:=hAny
     have hNear:=hSupport i t hi
     have hDom:=interval_weight_end_dom sup a b s L hs hL t hNear
     have hNB:N t≤B:=by grind
     have h1:=OrderedRing.mul_le_mul_of_nonneg_right hNB hn.1
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left hn.2 (show 0≤B by grind)
     have hSq:N t*N t≤B*(m:K):=by grind
     have h3:=OrderedRing.mul_le_mul_of_nonneg_left hSq hW0
     have h4:=OrderedRing.mul_le_mul_of_nonneg_right hDom (OrderedRing.mul_nonneg (show 0≤B by grind) hm)
     unfold w f g at *
     grind
 have hFG:P.valid (fun t=>f t+g t):=P.add _ _ hLeft hRight
 have h:=P.monotone _ _ (P.mul _ _ hW (P.mul _ _ hNv hNv)) (P.scale (B*(m:K)) _ hFG) hPoint
 rw[P.linear_scale _ _ hFG,P.linear_add _ _ hLeft hRight] at h
 have hF:=end_weight_integral_bound sup P VV MC 1 a L s (Or.inl rfl) hL hs hLeft hBinsL
 have hG:=end_weight_integral_bound sup P VV MC (-1) b L s (Or.inr rfl) hL hs hRight hBinsR
 have hSum:P.I f+P.I g≤8*posRoot sup 4 (s*L⁻¹)*L:=by grind
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_left hSum (OrderedRing.mul_nonneg (show 0≤B by grind) hm)
 have hFin:=Std.le_trans h hMul
 have hN1:L≠0:=by grind
 have hN2:c1≠0:=by grind
 have hN3:s≠0:=by grind
 have hEq:s*L⁻¹=c1⁻¹:=by unfold L;grind
 rw[hEq] at hFin
 unfold B L at hFin
 unfold energy
 grind
end R141IntervalRestrictedBase
#print axioms R141IntervalRestrictedBase.interval_weighted_caps_restricted

