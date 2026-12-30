
import R141CapWidthGeometry
import R141MarkedOccupancy
namespace R141IntervalBase
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedDyadic R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def endDistance (sgn t0 t:K):K:=sgn*(t-t0)
def endActive (sgn t0 L t:K):Prop:=0<endDistance sgn t0 t∧endDistance sgn t0 t≤L
def endBin (sgn t0 L:K)(j:Nat)(t:K):Prop:=
 L*coarseScale (K:=K) 1 (j+1)<endDistance sgn t0 t∧endDistance sgn t0 t≤L*coarseScale (K:=K) 1 j
noncomputable def endWeight (sup:SupExists (K:=K))(sgn t0 L s t:K):K:=open Classical in
 if endActive sgn t0 L t then posRoot sup 4 (s*(endDistance sgn t0 t)⁻¹) else 0
theorem coarse_one_antitone (i j:Nat)(h:i≤j):coarseScale (K:=K) 1 j≤coarseScale 1 i:=by
 unfold coarseScale
 apply power_index_antitone _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) (by grind)
 exact Nat.mul_le_mul_left _ h
theorem coarse_one_le_one (i:Nat):coarseScale (K:=K) 1 i≤1:=by
 have h:=coarse_one_antitone (K:=K) 0 i (by omega)
 change coarseScale (K:=K) 1 i≤power (2:K)⁻¹ 0 at h
 exact h
theorem end_bin_active (sgn t0 L:K)(hL:0<L)(j:Nat)(t:K)(h:endBin sgn t0 L j t):
 endActive sgn t0 L t:=by
 have hc:0<coarseScale (K:=K) 1 (j+1):=coarse_positive 1 (j+1)
 have hP:=OrderedRing.mul_pos hL hc
 have hU:=OrderedRing.mul_le_mul_of_nonneg_left (coarse_one_le_one (K:=K) j) (show 0≤L by grind)
 unfold endBin endActive at *
 grind
theorem end_bin_exists (sup:SupExists (K:=K))(sgn t0 L:K)(hL:0<L)(t:K)(h:endActive sgn t0 L t):
 ∃j:Nat,endBin sgn t0 L j t:=by
 let x:=endDistance sgn t0 t*L⁻¹
 have hi:0<L⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hL
 have hLn:L≠0:=by grind
 have hx:0<x:=OrderedRing.mul_pos h.1 hi
 have hX:=OrderedRing.mul_le_mul_of_nonneg_right h.2 (show 0≤L⁻¹ by grind)
 have hx1:x≤1:=by unfold x;grind
 obtain ⟨j,hj,hj'⟩:=coarse_bin sup 1 (by omega) x hx hx1
 have hm:=OrderedRing.mul_lt_mul_of_pos_left hj hL
 have hm2:=OrderedRing.mul_le_mul_of_nonneg_left hj' (show 0≤L by grind)
 unfold x at hm hm2
 have he:L*(endDistance sgn t0 t*L⁻¹)=endDistance sgn t0 t:=by grind
 rw[he] at hm hm2
 exact ⟨j,hm,hm2⟩
theorem end_bin_unique (sgn t0 L:K)(hL:0<L)(i j:Nat)(t:K)(hi:endBin sgn t0 L i t)(hj:endBin sgn t0 L j t):i=j:=by
 by_cases h:i=j
 · exact h
 · by_cases hij:i<j
   · have hM:=OrderedRing.mul_le_mul_of_nonneg_left (coarse_one_antitone (K:=K) (i+1) j (by omega)) (show 0≤L by grind)
     unfold endBin at hi hj
     grind
   · have hM:=OrderedRing.mul_le_mul_of_nonneg_left (coarse_one_antitone (K:=K) (j+1) i (by omega)) (show 0≤L by grind)
     unfold endBin at hi hj
     grind
theorem root_coarse_one (sup:SupExists (K:=K))(j:Nat):
 posRoot sup 4 (coarseScale (K:=K) 1 j)=power (2:K)⁻¹ j:=by
 apply root_eq sup 4 (by omega) _ _ (R141PoissonAnalytic.power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _)
 rw[power_iterate]
 unfold coarseScale denom
 have e:j*4=1*4^1*j:=by omega
 rw[e]
theorem end_weight_nonneg (sup:SupExists (K:=K))(sgn t0 L s:K)(hs:0<s)(t:K):
 0≤endWeight sup sgn t0 L s t:=by
 unfold endWeight
 split
 · rename_i h
   have hx:0<s*(endDistance sgn t0 t)⁻¹:=OrderedRing.mul_pos hs (Field.IsOrdered.inv_pos_iff.mpr h.1)
   exact Std.le_of_lt (root_spec sup 4 (by omega) _ hx).1
 · grind
theorem end_bin_weight_bound (sup:SupExists (K:=K))(sgn t0 L s:K)(hL:0<L)(hs:0<s)(j:Nat)(t:K)
 (h:endBin sgn t0 L j t):
 endWeight sup sgn t0 L s t≤posRoot sup 4 (s*L⁻¹)*power (2:K) (j+1):=by
 let d:=endDistance sgn t0 t
 let q:=coarseScale (K:=K) 1 (j+1)
 have hd:0<d:=(end_bin_active sgn t0 L hL j t h).1
 have hq:0<q:=coarse_positive 1 (j+1)
 have hLq:0<L*q:=OrderedRing.mul_pos hL hq
 have hD:=R141MarkedOccupancy.inverse_order (L*q) d hLq (by have h':L*q<d:=h.1;grind)
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left hD (show 0≤s by grind)
 have hEq:(L*q)⁻¹=L⁻¹*q⁻¹:=by
   have hne:L*q≠0:=by grind
   have hLn:L≠0:=by grind
   have hqn:q≠0:=by grind
   grind
 rw[hEq] at hM
 have hX:0<s*d⁻¹:=OrderedRing.mul_pos hs (Field.IsOrdered.inv_pos_iff.mpr hd)
 have hY:0<s*L⁻¹:=OrderedRing.mul_pos hs (Field.IsOrdered.inv_pos_iff.mpr hL)
 have hR:=root_mono sup 4 (by omega) (s*d⁻¹) (s*(L⁻¹*q⁻¹)) hX hM
 have he:s*(L⁻¹*q⁻¹)=(s*L⁻¹)*q⁻¹:=by grind
 rw[he,root_mul sup 4 (by omega) _ _ hY (Field.IsOrdered.inv_pos_iff.mpr hq),root_inverse sup 4 (by omega) q hq] at hR
 unfold q at hR
 rw[root_coarse_one,power_inverse (2:K) (by grind)] at hR
 have hP:0<power (2:K) (j+1):=R141PoissonAnalytic.power_positive _ (by grind) _
 have hPn:power (2:K) (j+1)≠0:=by grind
 have hInv:((power (2:K) (j+1))⁻¹)⁻¹=power (2:K) (j+1):=by grind
 rw[hInv] at hR
 unfold endWeight
 rw[if_pos (end_bin_active sgn t0 L hL j t h)]
 exact hR
end R141IntervalBase
#print axioms R141IntervalBase.end_bin_exists
#print axioms R141IntervalBase.end_bin_weight_bound

namespace R141IntervalBase
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedDyadic R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def endPiece (sup:SupExists (K:=K))(sgn t0 L s:K)(j:Nat)(t:K):K:=
 endWeight sup sgn t0 L s t*indicator (endBin sgn t0 L j) t
theorem end_piece_nonneg (sup:SupExists (K:=K))(sgn t0 L s:K)(hs:0<s)(j:Nat)(t:K):0≤endPiece sup sgn t0 L s j t:=
 OrderedRing.mul_nonneg (end_weight_nonneg sup sgn t0 L s hs t) (ind_pos _ t)
theorem end_piece_integral_bound (sup:SupExists (K:=K))(P:Volume K K)(VV:VerticalVolume P)
 (sgn t0 L s:K)(hSign:sgn=1∨sgn= -1)(hL:0<L)(hs:0<s)
 (hWeight:P.valid (endWeight sup sgn t0 L s))(j:Nat)(hBin:P.valid (indicator (endBin sgn t0 L j))):
 P.I (endPiece sup sgn t0 L s j)≤2*posRoot sup 4 (s*L⁻¹)*L*power (2:K)⁻¹ j:=by
 let c:=L*coarseScale (K:=K) 1 j
 let a:=posRoot sup 4 (s*L⁻¹)
 let M:=a*power (2:K) (j+1)
 have hc:0<c:=OrderedRing.mul_pos hL (coarse_positive 1 j)
 have ha:0<a:=(root_spec sup 4 (by omega) _ (OrderedRing.mul_pos hs (Field.IsOrdered.inv_pos_iff.mpr hL))).1
 have hM:0<M:=OrderedRing.mul_pos ha (R141PoissonAnalytic.power_positive _ (by grind) _)
 have hF:P.valid (endPiece sup sgn t0 L s j):=P.mul _ _ hWeight hBin
 have hI:P.I (endPiece sup sgn t0 L s j)≤M*c:=by
   rcases hSign with hSign|hSign
   · let A:=Interval t0 (t0+c)
     have hAv:P.valid (indicator A):=VV.interval_valid _ _
     have h:=P.monotone (endPiece sup sgn t0 L s j) (fun t=>M*indicator A t) hF (P.scale _ _ hAv) (by
       intro t
       classical
       by_cases h:endBin sgn t0 L j t
       · have hW:=end_bin_weight_bound sup sgn t0 L s hL hs j t h
         have h0:=end_bin_active sgn t0 L hL j t h
         have hA:A t:=by
           have hp:=h0.1
           have hu:=h.2
           unfold endDistance at hp hu
           rw[hSign] at hp hu
           change t0≤t∧t≤t0+c
           change (1:K)*(t-t0)≤c at hu
           grind
         unfold endPiece;rw[ind_eq_one _ _ h,ind_eq_one _ _ hA];unfold M a;grind
       · unfold endPiece;rw[ind_eq_zero _ _ h]
         have hh:=OrderedRing.mul_nonneg (show 0≤M by grind) (ind_pos (K:=K) A t)
         grind)
     rw[P.linear_scale _ _ hAv] at h
     have hV:=VV.interval_volume t0 (t0+c) (by grind)
     change vol P A≤t0+c-t0 at hV
     have hm:=OrderedRing.mul_le_mul_of_nonneg_left hV (show 0≤M by grind)
     unfold vol at hm
     grind
   · let A:=Interval (t0-c) t0
     have hAv:P.valid (indicator A):=VV.interval_valid _ _
     have h:=P.monotone (endPiece sup sgn t0 L s j) (fun t=>M*indicator A t) hF (P.scale _ _ hAv) (by
       intro t
       classical
       by_cases h:endBin sgn t0 L j t
       · have hW:=end_bin_weight_bound sup sgn t0 L s hL hs j t h
         have h0:=end_bin_active sgn t0 L hL j t h
         have hA:A t:=by
           have hp:=h0.1
           have hu:=h.2
           unfold endDistance at hp hu
           rw[hSign] at hp hu
           change t0-c≤t∧t≤t0
           change (-1:K)*(t-t0)≤c at hu
           grind
         unfold endPiece;rw[ind_eq_one _ _ h,ind_eq_one _ _ hA];unfold M a;grind
       · unfold endPiece;rw[ind_eq_zero _ _ h]
         have hh:=OrderedRing.mul_nonneg (show 0≤M by grind) (ind_pos (K:=K) A t)
         grind)
     rw[P.linear_scale _ _ hAv] at h
     have hV:=VV.interval_volume (t0-c) t0 (by grind)
     change vol P A≤t0-(t0-c) at hV
     have hm:=OrderedRing.mul_le_mul_of_nonneg_left hV (show 0≤M by grind)
     unfold vol at hm
     grind
 let b:=power (2:K)⁻¹ j
 let r:=power (2:K) j
 have hb:0<b:=R141PoissonAnalytic.power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _
 have hBR:b*r=1:=by unfold b r;rw[←power_product,show (2:K)⁻¹*2=1 by grind,power_one]
 have hDelta:coarseScale (K:=K) 1 j=power b 4:=by
   unfold coarseScale denom b
   rw[power_iterate]
   have e:1*4^1*j=j*4:=by omega
   rw[e]
 have hE:M*c=2*a*L*power b 3:=by
   unfold M c
   rw[hDelta]
   change a*(2*r)*(L*power b 4)=2*a*L*power b 3
   have h4:power b 4=b*power b 3:=rfl
   rw[h4]
   grind
 rw[hE] at hI
 have hb1:b≤1:=by
   have h:=coarse_one_le_one (K:=K) j
   have hP:=power_index_antitone ((2:K)⁻¹) (Field.IsOrdered.inv_pos_iff.mpr (by grind)) (by grind) 0 j (by omega)
   exact hP
 have hPow:power b 3≤b:=by
   have h:=power_index_antitone b hb hb1 1 3 (by omega)
   have e:power b 1=b:=by simp only[power];grind
   rwa[e] at h
 have hm:=OrderedRing.mul_le_mul_of_nonneg_left hPow (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind : 0≤(2:K)) (Std.le_of_lt ha)) (Std.le_of_lt hL))
 exact Std.le_trans hI hm

noncomputable def endPartial (sup:SupExists (K:=K))(sgn t0 L s:K)(n:Nat)(t:K):K:=
 sumV (fun j:Fin n=>endPiece sup sgn t0 L s j.val t)
theorem end_partial_eventual (sup:SupExists (K:=K))(sgn t0 L s:K)(hL:0<L)(t:K):
 ∃N:Nat,∀n,N≤n→endPartial sup sgn t0 L s n t=endWeight sup sgn t0 L s t:=by
 classical
 by_cases h:endActive sgn t0 L t
 · obtain ⟨j,hj⟩:=end_bin_exists sup sgn t0 L hL t h
   refine ⟨j+1,?_⟩
   intro n hn
   let j0:Fin n:=⟨j,by omega⟩
   have e:(fun i:Fin n=>endPiece sup sgn t0 L s i.val t)=
       (fun i=>unitV j0 i*endWeight sup sgn t0 L s t):=by
     funext i
     unfold endPiece unitV
     by_cases hi:i=j0
     · rw[if_pos hi]
       have he:i.val=j:=congrArg Fin.val hi
       rw[he,ind_eq_one _ _ hj];grind
     · rw[if_neg hi]
       have hN:¬endBin sgn t0 L i.val t:=by
         intro h
         exact hi (Fin.ext (end_bin_unique sgn t0 L hL i.val j t h hj))
       rw[ind_eq_zero _ _ hN];grind
   unfold endPartial
   rw[e,unit_sum]
 · refine ⟨0,?_⟩
   intro n hn
   have e:(fun i:Fin n=>endPiece sup sgn t0 L s i.val t)=(fun _=>0):=by
     funext i
     unfold endPiece
     rw[ind_eq_zero _ _ (fun hi=>h (end_bin_active sgn t0 L hL i.val t hi))]
     grind
   unfold endPartial
   rw[e,sum_zero]
   unfold endWeight
   rw[if_neg h]
theorem end_partial_nonneg (sup:SupExists (K:=K))(sgn t0 L s:K)(hs:0<s)(n:Nat)(t:K):
 0≤endPartial sup sgn t0 L s n t:=by
 unfold endPartial
 have h:=R141Packing.sum_le (fun _:Fin n=>(0:K)) (fun i=>endPiece sup sgn t0 L s i.val t)
   (fun i=>end_piece_nonneg sup sgn t0 L s hs i.val t)
 rwa[sum_zero] at h
theorem end_partial_mono (sup:SupExists (K:=K))(sgn t0 L s:K)(hs:0<s)(n N:Nat)(hn:n≤N)(t:K):
 endPartial sup sgn t0 L s n t≤endPartial sup sgn t0 L s N t:=by
 induction N with
 |zero=>
   have h:n=0:=by omega
   subst n;exact Std.le_refl _
 |succ N ih=>
   by_cases h:n=N+1
   · subst n;exact Std.le_refl _
   · have h1:=ih (by omega)
     have h2:=end_piece_nonneg sup sgn t0 L s hs N t
     have e:endPartial sup sgn t0 L s (N+1) t=endPartial sup sgn t0 L s N t+endPiece sup sgn t0 L s N t:=rfl
     rw[e];grind
theorem end_weight_integral_bound (sup:SupExists (K:=K))(P:Volume K K)(VV:VerticalVolume P)(MC:MonotoneVolume P)
 (sgn t0 L s:K)(hSign:sgn=1∨sgn= -1)(hL:0<L)(hs:0<s)
 (hWeight:P.valid (endWeight sup sgn t0 L s))(hBins:∀j,P.valid (indicator (endBin sgn t0 L j))):
 P.I (endWeight sup sgn t0 L s)≤4*posRoot sup 4 (s*L⁻¹)*L:=by
 let A:=2*posRoot sup 4 (s*L⁻¹)*L
 have hA:0<A:=by
   unfold A
   have h:0<posRoot sup 4 (s*L⁻¹):=(root_spec sup 4 (by omega) _ (OrderedRing.mul_pos hs (Field.IsOrdered.inv_pos_iff.mpr hL))).1
   exact OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) h) hL
 have hValid:∀n,P.valid (endPartial sup sgn t0 L s n):=by
   intro n
   exact finite_sum_valid P.toDomain _ (fun i:Fin n=>P.mul _ _ hWeight (hBins i.val))
 have hBound:∀n,P.I (endPartial sup sgn t0 L s n)≤4*posRoot sup 4 (s*L⁻¹)*L:=by
   intro n
   unfold endPartial
   have hv:∀i:Fin n,P.valid (endPiece sup sgn t0 L s i.val):=fun i=>P.mul _ _ hWeight (hBins i.val)
   rw[finite_sum_integral P _ hv]
   have h:=R141Packing.sum_le (fun i:Fin n=>P.I (endPiece sup sgn t0 L s i.val)) (fun i=>A*power (2:K)⁻¹ i.val)
      (fun i=>end_piece_integral_bound sup P VV sgn t0 L s hSign hL hs hWeight i.val (hBins i.val))
   rw[sumV_scale] at h
   have hG:=geom_bound ((2:K)⁻¹) (Field.IsOrdered.inv_nonneg_iff.mpr (by grind)) (by grind) n
   have he:(fun i:Fin n=>powN (2:K)⁻¹ i.val)=(fun i=>power (2:K)⁻¹ i.val):=by funext i;rw[dyadic_pow_same]
   rw[he,show (1-(2:K)⁻¹)⁻¹=2 by grind] at hG
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left hG (show 0≤A by grind)
   unfold A at hm
   grind
 exact MC.upper _ _ hValid hWeight (fun n t=>end_partial_nonneg sup sgn t0 L s hs n t)
   (fun n N hn t=>end_partial_mono sup sgn t0 L s hs n N hn t)
   (fun t=>end_partial_eventual sup sgn t0 L s hL t) _ hBound
end R141IntervalBase
#print axioms R141IntervalBase.end_weight_integral_bound

namespace R141IntervalBase
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedDyadic R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def nearDistance (a b t:K):K:=open Classical in if t-a≤b-t then t-a else b-t
noncomputable def intervalWeight (sup:SupExists (K:=K))(a b s t:K):K:=open Classical in
 if a<t∧t<b then posRoot sup 4 (s*(2*nearDistance a b t)⁻¹) else 0
theorem interval_weight_nonneg (sup:SupExists (K:=K))(a b s:K)(hs:0<s)(t:K):0≤intervalWeight sup a b s t:=by
 unfold intervalWeight
 split
 · rename_i h
   have hD:0<nearDistance a b t:=by unfold nearDistance;split<;>grind
   have hp:0<s*(2*nearDistance a b t)⁻¹:=OrderedRing.mul_pos hs (Field.IsOrdered.inv_pos_iff.mpr (by grind))
   exact Std.le_of_lt (root_spec sup 4 (by omega) _ hp).1
 · grind
theorem interval_weight_end_dom (sup:SupExists (K:=K))(a b s L:K)(hs:0<s)(_hL:0<L)(t:K)
 (hNear:nearDistance a b t≤L):
 intervalWeight sup a b s t≤endWeight sup 1 a L s t+endWeight sup (-1) b L s t:=by
 have hLeft:=end_weight_nonneg sup 1 a L s hs t
 have hRight:=end_weight_nonneg sup (-1) b L s hs t
 unfold intervalWeight
 by_cases h:a<t∧t<b
 · rw[if_pos h]
   by_cases hn:t-a≤b-t
   · have hD:nearDistance a b t=t-a:=by unfold nearDistance;rw[if_pos hn]
     have hDpos:0<t-a:=by grind
     have hAct:endActive (1:K) a L t:=by unfold endActive endDistance;rw[hD] at hNear;grind
     have hInv:=R141MarkedOccupancy.inverse_order (t-a) (2*(t-a)) hDpos (by grind)
     have hM:=OrderedRing.mul_le_mul_of_nonneg_left hInv (show 0≤s by grind)
     have hp:0<s*(2*(t-a))⁻¹:=OrderedRing.mul_pos hs (Field.IsOrdered.inv_pos_iff.mpr (by grind))
     have hR:=root_mono sup 4 (by omega) _ _ hp hM
     rw[hD]
     have hE:endWeight sup 1 a L s t=posRoot sup 4 (s*(t-a)⁻¹):=by
       unfold endWeight;rw[if_pos hAct]
       unfold endDistance
       have e:(1:K)*(t-a)=t-a:=by grind
       rw[e]
     rw[hE];grind
   · have hD:nearDistance a b t=b-t:=by unfold nearDistance;rw[if_neg hn]
     have hDpos:0<b-t:=by grind
     have hAct:endActive (-1:K) b L t:=by unfold endActive endDistance;rw[hD] at hNear;grind
     have hInv:=R141MarkedOccupancy.inverse_order (b-t) (2*(b-t)) hDpos (by grind)
     have hM:=OrderedRing.mul_le_mul_of_nonneg_left hInv (show 0≤s by grind)
     have hp:0<s*(2*(b-t))⁻¹:=OrderedRing.mul_pos hs (Field.IsOrdered.inv_pos_iff.mpr (by grind))
     have hR:=root_mono sup 4 (by omega) _ _ hp hM
     rw[hD]
     have hE:endWeight sup (-1) b L s t=posRoot sup 4 (s*(b-t)⁻¹):=by
       unfold endWeight;rw[if_pos hAct]
       unfold endDistance
       have e:(-1:K)*(t-b)=b-t:=by grind
       rw[e]
     rw[hE];grind
 · rw[if_neg h];grind

theorem interval_part_count {m:Nat}(P:Volume K K)(VV:VerticalVolume P)(part:Fin m→K→Prop)
 (hPart:∀i,P.valid (indicator (part i)))(hDis:∀i j t,i≠j→part i t→¬part j t)
 (a b s c l:K)(hs:0<s)(hc:0<c)(hl:0<l)
 (hVol:∀i,l*s≤vol P (part i))
 (hSupport:∀i t,part i t→Interval a (a+c*s) t∨Interval (b-c*s) b t):
 (m:K)≤2*c*l⁻¹:=by
 let A:=Interval a (a+c*s)
 let B:=Interval (b-c*s) b
 have hcs:0<c*s:=OrderedRing.mul_pos hc hs
 have hAV:P.valid (indicator A):=VV.interval_valid _ _
 have hBV:P.valid (indicator B):=VV.interval_valid _ _
 have hF:P.valid (countSet (K:=K) part):=finite_sum_valid P.toDomain _ hPart
 have hPoint:∀t,countSet (K:=K) part t≤indicator A t+indicator B t:=by
   intro t
   have h:=sum_ind_disjoint (K:=K) part (fun x=>A x∨B x) t (fun i hi=>hSupport i t hi) (fun i j hn hi=>hDis i j t hn hi)
   change countSet (K:=K) part t≤indicator (fun x=>A x∨B x) t at h
   have hB:indicator (K:=K) (fun x=>A x∨B x) t≤indicator A t+indicator B t:=by
     classical
     by_cases ha:A t <;> by_cases hb:B t
     · rw[ind_eq_one (fun x=>A x∨B x) t (Or.inl ha),ind_eq_one _ _ ha,ind_eq_one _ _ hb];grind
     · rw[ind_eq_one (fun x=>A x∨B x) t (Or.inl ha),ind_eq_one _ _ ha,ind_eq_zero _ _ hb];grind
     · rw[ind_eq_one (fun x=>A x∨B x) t (Or.inr hb),ind_eq_zero _ _ ha,ind_eq_one _ _ hb];grind
     · rw[ind_eq_zero (fun x=>A x∨B x) t (fun h=>h.elim ha hb),ind_eq_zero _ _ ha,ind_eq_zero _ _ hb];grind
   exact Std.le_trans h hB
 have h:=P.monotone _ _ hF (P.add _ _ hAV hBV) hPoint
 rw[P.linear_add _ _ hAV hBV] at h
 unfold countSet at h
 rw[finite_sum_integral P _ hPart] at h
 have hM:=R141Packing.sum_le (fun _:Fin m=>l*s) (fun i=>vol P (part i)) hVol
 rw[sum_const] at hM
 have hA:=VV.interval_volume a (a+c*s) (by grind)
 have hB:=VV.interval_volume (b-c*s) b (by grind)
 unfold vol at hM hA hB
 have hBound:(m:K)*l*s≤2*c*s:=by unfold A B at h;grind
 have hls:0<l*s:=OrderedRing.mul_pos hl hs
 have hi:0<(l*s)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hls
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_right hBound (show 0≤(l*s)⁻¹ by grind)
 have hN:l*s≠0:=by grind
 have hN2:l≠0:=by grind
 have hN3:s≠0:=by grind
 have e1:((m:K)*l*s)*(l*s)⁻¹=(m:K):=by grind
 have e2:(2*c*s)*(l*s)⁻¹=2*c*l⁻¹:=by grind
 rwa[e1,e2] at hMul

theorem interval_weighted_caps (sup:SupExists (K:=K)){m:Nat}(P:Volume K K)(VV:VerticalVolume P)(MC:MonotoneVolume P)
 (D part:Fin m→K→Prop)(hD:∀i,P.valid (indicator (D i)))(hPart:∀i,P.valid (indicator (part i)))
 (hDis:∀i j t,i≠j→part i t→¬part j t)
 (a b s c0 c1 l:K)(hs:0<s)(hc0:0<c0)(hc1:0<c1)(hl:0<l)
 (hVol:∀i,l*s≤vol P (part i))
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
 have hNbound:(m:K)≤B:=interval_part_count P VV part hPart hDis a b s c0 l hs hc0 hl hVol hPartSupport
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
end R141IntervalBase
#print axioms R141IntervalBase.interval_part_count
#print axioms R141IntervalBase.interval_weighted_caps

