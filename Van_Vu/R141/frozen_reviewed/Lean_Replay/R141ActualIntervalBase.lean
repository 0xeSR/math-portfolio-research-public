import R141IntervalRestrictedBase
namespace R141ActualIntervalBase
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141IntervalBase R141IntervalRestrictedBase R141ActualWeightedStep
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def lineVec (t:K):V (K:=K) 1:=fun _=>t
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem line_ext (x y:V (K:=K) 1)(h:x 0=y 0):x=y:=by funext i;have he:i=0:=Fin.ext (by omega);rw[he,h]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_line (u x:V (K:=K) 1):dot u x=u 0*x 0:=by
 unfold dot sumV
 have h:(Fin.last 0:Fin 1)=0:=rfl
 rw[h];change (0:K)+u 0*x 0=u 0*x 0;grind
theorem interval_body_eq (A:V (K:=K) 1→Prop)(hC:Convex A)(a b:K)(ha:A (lineVec a))(hb:A (lineVec b))
 (hl:∀x,A x→a≤x 0)(hu:∀x,A x→x 0≤b):
 A=(fun x=>Interval a b (x 0)):=by
 funext x;apply propext;constructor
 · intro hx;exact ⟨hl x hx,hu x hx⟩
 · intro hx
   by_cases hab:a=b
   · have he:x=lineVec a:=by apply line_ext;change x 0=a;have h1:=hx.1;have h2:=hx.2;grind
     rwa[he]
   · have haB:a≤b:=hu (lineVec a) ha
     have hp:0<b-a:=by grind
     have hi:0<(b-a)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hp
     let c:=(x 0-a)*(b-a)⁻¹
     have hc:0≤c:=OrderedRing.mul_nonneg (by have h:=hx.1;grind) (by grind)
     have hc1:c≤1:=by
       have h:=hx.2
       have hT:=OrderedRing.mul_le_mul_of_nonneg_right (show x 0-a≤b-a by grind) (show 0≤(b-a)⁻¹ by grind)
       unfold c;grind
     have H:=hC (lineVec b) (lineVec a) c hc hc1 hb ha
     have he:mix c (lineVec b) (lineVec a)=x:=by
       apply line_ext
       unfold mix lineVec c
       have hNe:b-a≠0:=by grind
       grind
     rwa[he] at H
structure LineVolumeModel (M:AffineVolumeModel 1 K)(P:Volume (V (K:=K) 1) K)(P0 Q0:Volume K K)(BodySupport:V (K:=K) 1→Prop) where
 interval_valid:∀a b,M.valid (fun x=>Interval a b (x 0))
 interval_measure:∀a b,a≤b→M.vol (fun x=>Interval a b (x 0))=b-a
 part_valid:∀B,M.valid B→(∀x,B x→BodySupport x)→Q0.valid (indicator (fun t=>B (lineVec t)))
 part_measure:∀B,M.valid B→(∀x,B x→BodySupport x)→vol Q0 (fun t=>B (lineVec t))=M.vol B
 energy_coordinate:∀w F,P.valid w→P.valid F→P0.valid (fun t=>w (lineVec t))→P0.valid (fun t=>F (lineVec t))→
   energy P w F=energy P0 (fun t=>w (lineVec t)) (fun t=>F (lineVec t))
theorem interval_symmetric_volume (M:AffineVolumeModel 1 K)(P:Volume (V (K:=K) 1) K)(P0 Q0:Volume K K)
 {BodySupport:V (K:=K) 1→Prop}(L:LineVolumeModel M P P0 Q0 BodySupport)(a b t:K)(h:Interval a b t):
 symmetricVolumeAt M (fun x=>Interval a b (x 0)) (lineVec t)=2*nearDistance a b t:=by
 let A:=fun x:V (K:=K) 1=>Interval a b (x 0)
 let w:=nearDistance a b t
 have hw:0≤w:=by unfold w nearDistance;have h1:=h.1;have h2:=h.2;split<;>grind
 have hT:∀y:V (K:=K) 1,TransSet (neg (lineVec t)) A y↔Interval (a-t) (b-t) (y 0):=by
   intro y
   constructor
   · intro hy
     obtain ⟨v,hv,he⟩:=hy
     have h1:=congrArg (fun x:V (K:=K) 1=>x 0) he
     unfold A Interval at hv
     unfold add neg lineVec at h1
     unfold Interval
     grind
   · intro hy
     refine ⟨lineVec (y 0+t),?_,?_⟩
     · unfold A Interval lineVec at *;grind
     · apply line_ext;unfold add neg lineVec;grind
 have hE:SymRegion (TransSet (neg (lineVec t)) A)=(fun y=>Interval (-w) w (y 0)):=by
   funext y;apply propext
   unfold SymRegion
   rw[hT y,hT (neg y)]
   unfold Interval neg w nearDistance
   split<;>grind
 unfold symmetricVolumeAt
 rw[hE,L.interval_measure _ _ (by grind)]
 grind
theorem interval_cap_near {A:Type}(normal:A→V (K:=K) 1)(off:A→K)
 (M:AffineVolumeModel 1 K)(P:Volume (V (K:=K) 1) K)(P0 Q0:Volume K K)(L:LineVolumeModel M P P0 Q0 (Body normal off))
 (a b:K)(hBody:Body normal off=(fun x=>Interval a b (x 0)))(hAv:M.valid (Body normal off))
 (u:V (K:=K) 1)(c s hi:K)(_hs:0<s)(_hhi:0<hi)(hVol:M.vol (Capped (Body normal off) u c)≤hi*s)
 (t:K)(h:Capped (Body normal off) u c (lineVec t)):
 Interval a (a+hi*s) t∨Interval (b-hi*s) b t:=by
 have hT:Interval a b t:=by have h1:=h.1;rw[hBody] at h1;exact h1
 have hDot:u 0*t≤c:=by have h1:=h.2;rw[dot_line] at h1;exact h1
 by_cases hu:0≤u 0
 · have hSub:∀x:V (K:=K) 1,Interval a t (x 0)→Capped (Body normal off) u c x:=by
     intro x hx
     have hz:=OrderedRing.mul_le_mul_of_nonneg_left hx.2 hu
     exact ⟨by rw[hBody];exact ⟨hx.1,Std.le_trans hx.2 hT.2⟩,by rw[dot_line];exact Std.le_trans hz hDot⟩
   have hV:=M.mono _ _ (L.interval_valid a t) (M.cap_valid _ hAv _ _) hSub
   rw[L.interval_measure _ _ hT.1] at hV
   have H:=Std.le_trans hV hVol
   exact Or.inl ⟨hT.1,by grind⟩
 · have hSub:∀x:V (K:=K) 1,Interval t b (x 0)→Capped (Body normal off) u c x:=by
     intro x hx
     have hz:=OrderedRing.mul_le_mul_of_nonneg_left hx.1 (show 0≤ -(u 0) by grind)
     refine ⟨by rw[hBody];exact ⟨Std.le_trans hT.1 hx.1,hx.2⟩,?_⟩
     rw[dot_line]
     grind
   have hV:=M.mono _ _ (L.interval_valid t b) (M.cap_valid _ hAv _ _) hSub
   rw[L.interval_measure _ _ hT.2] at hV
   have H:=Std.le_trans hV hVol
   exact Or.inr ⟨by grind,hT.2⟩
set_option maxHeartbeats 2000000 in
theorem actual_interval_separated_bound (sup:SupExists (K:=K)){A:Type}{m:Nat}
 (M:AffineVolumeModel 1 K)(P:Volume (V (K:=K) 1) K)(P0 Q0:Volume K K)
 (VP:VerticalVolume P0)(VQ:VerticalVolume Q0)(MC:MonotoneVolume P0)
 (normal:A→V (K:=K) 1)(off:A→K)(hAv:M.valid (Body normal off))(L:LineVolumeModel M P P0 Q0 (Body normal off))
 (a b:K)(hBody:Body normal off=(fun x=>Interval a b (x 0)))
 (u:Fin m→V (K:=K) 1)(c:Fin m→K)(part:Fin m→V (K:=K) 1→Prop)
 (hPart:∀i,M.valid (part i))(hSub:∀i x,part i x→Capped (Body normal off) (u i) (c i) x)
 (hDis:∀i j x,i≠j→part i x→¬part j x)
 (s lo hi:K)(hs:0<s)(hlo:0<lo)(hhi:0<hi)
 (hPvol:∀i,lo*s≤M.vol (part i))(hCvol:∀i,M.vol (Capped (Body normal off) (u i) (c i))≤hi*s)
 (hw:P.valid (actualWeight sup M (Body normal off) s))
 (hw0:P0.valid (fun t=>actualWeight sup M (Body normal off) s (lineVec t)))
 (hD:∀i,P.valid (indicator (fun x=>Capped (Body normal off) (u i) (c i) x∧0<symmetricVolumeAt M (Body normal off) x)))
 (hD0:∀i,P0.valid (indicator (fun t=>Capped (Body normal off) (u i) (c i) (lineVec t)∧0<symmetricVolumeAt M (Body normal off) (lineVec t))))
 (hW:P0.valid (intervalWeight sup a b s))
 (hLeft:P0.valid (endWeight sup 1 a (hi*s) s))(hRight:P0.valid (endWeight sup (-1) b (hi*s) s))
 (hBinsL:∀j,P0.valid (indicator (endBin 1 a (hi*s) j)))(hBinsR:∀j,P0.valid (indicator (endBin (-1) b (hi*s) j))):
 energy P (actualWeight sup M (Body normal off) s) (countSet (fun i x=>Capped (Body normal off) (u i) (c i) x∧0<symmetricVolumeAt M (Body normal off) x))≤
 16*hi*lo⁻¹*hi*posRoot sup 4 hi⁻¹*(m:K)*s:=by
 let A0:=Body normal off
 let D:=fun i x=>Capped A0 (u i) (c i) x∧0<symmetricVolumeAt M A0 x
 let D0:=fun i t=>D i (lineVec t)
 let q:=fun i t=>part i (lineVec t)
 let w:=actualWeight sup M A0 s
 let N:=countSet (K:=K) D
 let N0:=countSet (K:=K) D0
 let W:=intervalWeight sup a b s
 have hN:P.valid N:=finite_sum_valid P.toDomain _ hD
 have hN0:P0.valid N0:=finite_sum_valid P0.toDomain _ hD0
 have hN_eq:(fun t=>N (lineVec t))=N0:=rfl
 have hQ:∀i,Q0.valid (indicator (q i)):=fun i=>L.part_valid _ (hPart i) (fun x hx=>(hSub i x hx).1)
 have hMass:∀i,lo*s≤vol Q0 (q i):=by intro i;unfold q;rw[L.part_measure _ (hPart i) (fun x hx=>(hSub i x hx).1)];exact hPvol i
 have hSupport:∀i t,q i t→Interval a (a+hi*s) t∨Interval (b-hi*s) b t:=fun i t h=>interval_cap_near normal off M P P0 Q0 L a b hBody hAv (u i) (c i) s hi hs hhi (hCvol i) t (hSub i _ h)
 have hNear:∀i t,D0 i t→nearDistance a b t≤hi*s:=by
   intro i t h
   have ho:=interval_cap_near normal off M P P0 Q0 L a b hBody hAv (u i) (c i) s hi hs hhi (hCvol i) t h.1
   unfold nearDistance
   rcases ho with h1|h1
   · have ht:=h1.2
     split<;>grind
   · have ht:=h1.1
     split<;>grind
 have H:=interval_weighted_caps_restricted sup P0 Q0 VP VQ MC D0 q hD0 hQ (fun i j t hij h=>hDis i j _ hij h)
   a b s hi hi lo hs hhi hhi hlo hMass hSupport hNear hW hLeft hRight hBinsL hBinsR
 have hEq:∀t,w (lineVec t)*(N0 t*N0 t)=W t*(N0 t*N0 t):=by
   intro t
   by_cases h:N0 t=0
   · rw[h];grind
   · have hSome:∃i,D0 i t:=by
       apply Classical.byContradiction
       intro hn
       exact h (count_zero D0 t (fun i hi=>hn ⟨i,hi⟩))
     obtain ⟨i,hi0⟩:=hSome
     have ht:Interval a b t:=by have H:=hi0.1.1;change Body normal off (lineVec t) at H;rw[hBody] at H;exact H
     have hSym:symmetricVolumeAt M A0 (lineVec t)=2*nearDistance a b t:=by unfold A0;rw[hBody];exact interval_symmetric_volume M P P0 Q0 L a b t ht
     have hp:0<symmetricVolumeAt M A0 (lineVec t):=hi0.2
     have hDist:0<nearDistance a b t:=by rw[hSym] at hp;grind
     have hh:a<t∧t<b:=by unfold nearDistance at hDist;split at hDist<;>grind
     have hW_eq:w (lineVec t)=W t:=by
       unfold w actualWeight W intervalWeight safeRatio
       rw[if_pos hh,if_pos hp,hSym]
       rfl
     rw[hW_eq]
 have hE:=L.energy_coordinate w N hw hN hw0 (by rw[hN_eq];exact hN0)
 rw[hN_eq] at hE
 change energy P w N≤_
 rw[hE]
 unfold energy at H ⊢
 have he:(fun t=>w (lineVec t)*(N0 t*N0 t))=(fun t=>W t*(N0 t*N0 t)):=funext hEq
 rw[he]
 exact H
end R141ActualIntervalBase
#print axioms R141ActualIntervalBase.actual_interval_separated_bound

