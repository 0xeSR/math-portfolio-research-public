import R141WeightedRecursive
namespace R141CutoffMoments
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement R141GeneralWeightedStep R141ActualIntervalBase R141IntervalBase R141WeightedRecursive
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
structure CutoffVolume {Ω:Type}(P:Volume Ω K)(Q:Nat→Volume Ω K)(good:Ω→Prop) where
 cut:Nat→Ω→Prop
 indicator_valid:∀k,P.valid (indicator (cut k))
 increasing:∀k l,k≤l→∀x,cut k x→cut l x
 eventual:∀x,good x→∃k,cut k x
 restriction:∀k f,P.valid f→(Q k).valid f→(Q k).I f=P.I (fun x=>indicator (cut k) x*f x)
theorem cutoff_bound {Ω:Type}(P:Volume Ω K)(MC:MonotoneVolume P)(Q:Nat→Volume Ω K)(good:Ω→Prop)(C:CutoffVolume P Q good)
 (f:Ω→K)(hf:P.valid f)(hQ:∀k,(Q k).valid f)(h0:∀x,0≤f x)(hOff:∀x,¬good x→f x=0)(B:K)
 (hB:∀k,(Q k).I f≤B):
 P.I f≤B:=by
 let g:=fun k x=>indicator (K:=K) (C.cut k) x*f x
 have hg:∀k,P.valid (g k):=fun k=>P.mul _ _ (C.indicator_valid k) hf
 have hPos:∀k x,0≤g k x:=fun k x=>OrderedRing.mul_nonneg (ind_pos _ _) (h0 x)
 have hm:∀k l,k≤l→∀x,g k x≤g l x:=by
   intro k l hkl x
   unfold g
   apply OrderedRing.mul_le_mul_of_nonneg_right _ (h0 x)
   by_cases hk:C.cut k x
   · rw[ind_eq_one _ _ hk,ind_eq_one _ _ (C.increasing k l hkl x hk)]
     exact Std.le_refl _
   · rw[ind_eq_zero _ _ hk]
     exact ind_pos _ _
 have he:∀x,∃k,∀l,k≤l→g l x=f x:=by
   intro x
   by_cases h:good x
   · obtain ⟨k,hk⟩:=C.eventual x h
     refine ⟨k,?_⟩
     intro l hl
     unfold g
     rw[ind_eq_one _ _ (C.increasing k l hl x hk),Semiring.one_mul]
   · refine ⟨0,?_⟩
     intro l hl
     unfold g
     rw[hOff x h,Semiring.mul_zero]
 have hBound:∀k,P.I (g k)≤B:=by intro k;unfold g;rw[←C.restriction k f hf (hQ k)];exact hB k
 exact MC.upper g f hg hf hPos hm he B hBound
theorem cap_symmetric_volume_upper {A:Type}{d:Nat}(M:AffineVolumeModel d K)
 (normal:A→V (K:=K) d)(off:A→K)(hAv:M.valid (Body normal off))
 (u p x:V (K:=K) d)(b:K)(hp:Body normal off p)(hMin:∀y,Body normal off y→dot u p≤dot u y)
 (hx:Capped (Body normal off) u b x):
 symmetricVolumeAt M (Body normal off) x≤power (2:K) d*M.vol (Capped (Body normal off) u b):=by
 let A0:=Body normal off
 let S:=Body normal (shiftOffsets normal off x)
 let v:=b-dot u x
 let pp:=add (neg x) p
 have hS:S=TransSet (neg x) A0:=shifted_body_eq normal off x
 have hSv:M.valid S:=by rw[hS];exact M.trans_valid _ _ hAv
 have hv:0≤v:=by have h:=hx.2;unfold v;grind
 have hp':S pp:=by rw[hS];exact ⟨p,hp,rfl⟩
 have hMin':∀y,S y→dot u pp≤dot u y:=by
   intro y hy;rw[hS] at hy
   obtain ⟨z,hz,rfl⟩:=hy
   unfold pp;rw[dot_add,dot_add]
   have h:=hMin z hz
   grind
 have hEq:Capped S u v=TransSet (neg x) (Capped A0 u b):=by rw[hS];exact (shifted_cap_eq A0 x u b).symm
 obtain ⟨hTv,hTC,hDT,hST,hTvol⟩:=section_cap_doubled M S hSv (body_convex _ _) u v hv pp hp' hMin'
 have hSym:M.valid (SymRegion S):=affine_inter_valid M _ _ hSv (M.neg_valid _ hSv)
 have H:=M.mono _ _ hSym hTv hST
 rw[hEq,M.trans _ _ (M.cap_valid _ hAv _ _)] at hTvol
 have h:=Std.le_trans H hTvol
 change M.vol (SymRegion S)≤_ at h
 unfold S at h
 rw[shifted_body_eq] at h
 exact h
theorem cap_ratio_lower (d:Nat)(s v hi:K)(hs:0<s)(hv:0<v)(hhi:0<hi)(h:v≤power (2:K) d*hi*s):
 (power (2:K) d*hi)⁻¹≤s*v⁻¹:=by
 let C:=power (2:K) d*hi
 have hC:0<C:=OrderedRing.mul_pos (power_positive _ (by grind) _) hhi
 have hCS:0<C*s:=OrderedRing.mul_pos hC hs
 have hI:=inverse_order v (C*s) hv h
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left hI (show 0≤s by grind)
 have he:s*(C*s)⁻¹=C⁻¹:=by
   rw[Field.inv_mul]
   have hN:s≠0:=by grind
   grind
 rwa[he] at hM
structure BodyBoundaryAE {d:Nat}(P:Volume (V (K:=K) d) K)(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop) where
 agree:∀f g,P.valid f→P.valid g→
   (∀x,(¬A x∨0<symmetricVolumeAt M A x)→f x=g x)→P.I f=P.I g
noncomputable def countRatioConstant (sup:SupExists (K:=K))(d:Nat)(lo hi:K):K:=
 posRoot sup d (polarMultiplicityConstant d lo hi*(power (2:K) d*hi))
noncomputable def secondMomentConstant (sup:SupExists (K:=K))(d:Nat)(lo hi:K):K:=
 (posRoot sup (denom d) ((power (2:K) d*hi)⁻¹))⁻¹*recursiveConstant sup d lo hi
noncomputable def higherMomentConstant (sup:SupExists (K:=K))(d:Nat)(lo hi:K):K:=
 posRoot sup (denom d) (countRatioConstant sup d lo hi)*recursiveConstant sup d lo hi
set_option maxHeartbeats 4000000 in
theorem actual_separated_multiplicity_moments (sup:SupExists (K:=K)){A:Type}{d m:Nat}
 (M:AffineVolumeModel (d+1) K)(L:LinearVolume M)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:M.valid (Body normal off))
 (P:Volume (V (K:=K) (d+1)) K)(MC:MonotoneVolume P)(AE:BodyBoundaryAE P M (Body normal off))
 (Q:Nat→Volume (V (K:=K) (d+1)) K)
 (Cut:CutoffVolume P Q (fun x=>0<symmetricVolumeAt M (Body normal off) x))
 (Trees:∀k,WeightedModelTree sup A (d+1) M normal off (Q k))
 (u p:Fin m→V (K:=K) (d+1))(b:Fin m→K)(part:Fin m→V (K:=K) (d+1)→Prop)
 (hu:∀i,∃j,u i j≠0)(hp:∀i,Body normal off (p i))(hMin:∀i x,Body normal off x→dot (u i) (p i)≤dot (u i) x)
 (hPart:∀i,M.valid (part i))(hSub:∀i x,part i x→Capped (Body normal off) (u i) (b i) x)
 (hDis:∀i j x,i≠j→part i x→¬part j x)
 (s lo hi:K)(hs:0<s)(hlo:0<lo)(hhi:0<hi)
 (hPvol:∀i,lo*s≤M.vol (part i))(hCvol:∀i,M.vol (Capped (Body normal off) (u i) (b i))≤hi*s)
 (hPolar:∀x,Body normal off x→0<symmetricVolumeAt M (Body normal off) x→Nonempty (PolarBodyData M normal (shiftOffsets normal off x)))
 (hF:P.valid (countSet (K:=K) (fun i=>Capped (Body normal off) (u i) (b i))))
 (hFP:P.valid (fun x=>pPow sup (d+1) (countSet (K:=K) (fun i=>Capped (Body normal off) (u i) (b i)) x)))
 (hN:P.valid (countSet (K:=K) (fun i x=>Capped (Body normal off) (u i) (b i) x∧0<symmetricVolumeAt M (Body normal off) x)))
 (hNP:P.valid (fun x=>pPow sup (d+1) (countSet (K:=K) (fun i y=>Capped (Body normal off) (u i) (b i) y∧0<symmetricVolumeAt M (Body normal off) y) x)))
 (hQN:∀k,(Q k).valid (countSet (K:=K) (fun i x=>Capped (Body normal off) (u i) (b i) x∧0<symmetricVolumeAt M (Body normal off) x)))
 (hQNP:∀k,(Q k).valid (fun x=>pPow sup (d+1) (countSet (K:=K) (fun i y=>Capped (Body normal off) (u i) (b i) y∧0<symmetricVolumeAt M (Body normal off) y) x)))
 (hQw:∀k,(Q k).valid (actualWeight sup M (Body normal off) s)):
 let F:=countSet (K:=K) (fun i=>Capped (Body normal off) (u i) (b i))
 P.I (fun x=>F x*F x)≤secondMomentConstant sup (d+1) lo hi*(m:K)*s∧
 P.I (fun x=>pPow sup (d+1) (F x))≤higherMomentConstant sup (d+1) lo hi*(m:K)*s:=by
 dsimp only
 let A0:=Body normal off
 let F:=countSet (K:=K) (fun i=>Capped A0 (u i) (b i))
 let N:=countSet (K:=K) (fun i x=>Capped A0 (u i) (b i) x∧0<symmetricVolumeAt M A0 x)
 let X:=safeRatio s (symmetricVolumeAt M A0)
 let w:=actualWeight sup M A0 s
 let c:K:=(power (2:K) (d+1)*hi)⁻¹
 let C:=countRatioConstant sup (d+1) lo hi
 let B:=recursiveConstant sup (d+1) lo hi*s*(m:K)
 have hc:0<c:=Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos (power_positive _ (by grind) _) hhi)
 have hCp:0<polarMultiplicityConstant (d+1) lo hi:=polar_multiplicity_constant_pos _ _ _ hlo hhi
 have hC:0<C:=by unfold C countRatioConstant; exact (root_spec sup (d+1) (by omega) _ (OrderedRing.mul_pos hCp (OrderedRing.mul_pos (R141PoissonAnalytic.power_positive (2:K) (by grind) (d+1)) hhi))).1
 have hBn:0≤B:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (recursive_constant_nonneg sup _ _ _ hlo hhi) (by grind)) (R141AdmissibleCoupling.nat_nonneg _)
 have hN0:∀x,0≤N x:=fun x=>R141Packing.count_nonnegative _ x
 have hX:∀x,0<X x:=safe_ratio_pos s hs _
 have hEq:∀x,0<symmetricVolumeAt M A0 x→N x=F x:=by
   intro x hx
   unfold N F countSet
   congr 1
   funext i
   by_cases h:Capped A0 (u i) (b i) x
   · rw[ind_eq_one (fun y=>Capped A0 (u i) (b i) y∧0<symmetricVolumeAt M A0 y) x ⟨h,hx⟩,ind_eq_one (Capped A0 (u i) (b i)) x h]
   · rw[ind_eq_zero (fun y=>Capped A0 (u i) (b i) y∧0<symmetricVolumeAt M A0 y) x (fun h0=>h h0.1),ind_eq_zero (Capped A0 (u i) (b i)) x h]
 have hBound:∀x,0<N x→N x≤C*X x∧c≤X x:=by
   intro x hx
   have hSome:∃i,Capped A0 (u i) (b i) x∧0<symmetricVolumeAt M A0 x:=by
     apply Classical.byContradiction
     intro h
     have h0:=count_zero (K:=K) (fun i y=>Capped A0 (u i) (b i) y∧0<symmetricVolumeAt M A0 y) x (fun i hi=>h ⟨i,hi⟩)
     change N x=0 at h0
     grind
   obtain ⟨i,hi0⟩:=hSome
   have hPos:=hi0.2
   have hV:=cap_symmetric_volume_upper M normal off hAv (u i) (p i) x (b i) (hp i) (hMin i) hi0.1
   have hV2:=OrderedRing.mul_le_mul_of_nonneg_left (hCvol i) (Std.le_of_lt (power_positive (2:K) (by grind) (d+1)))
   have hR: c≤X x:=by
     unfold X safeRatio
     rw[if_pos hPos]
     exact cap_ratio_lower (d+1) s _ hi hs hPos hhi (Std.le_trans hV (by grind))
   have hpData:=Classical.choice (hPolar x hi0.1.1 hPos)
   have hPow:=actual_pointwise_polar_bound sup M L normal off hAv x hi0.1.1 hpData u p b part hu hp hMin hPart hSub hDis s lo hi hs hlo hhi hPvol hCvol
   change power (F x) (d+1)≤polarMultiplicityConstant (d+1) lo hi*power (s*(symmetricVolumeAt M A0 x)⁻¹) d at hPow
   rw[←hEq x hPos] at hPow
   have hXX:X x=s*(symmetricVolumeAt M A0 x)⁻¹:=by unfold X safeRatio;rw[if_pos hPos]
   rw[←hXX] at hPow
   have hLin:=multiplicity_linear_from_power sup (d+1) (by omega) (N x) (X x) (polarMultiplicityConstant (d+1) lo hi) c (hN0 x) (hX x) hCp hc hR hPow
   have he:c⁻¹=power (2:K) (d+1)*hi:=by unfold c;grind
   rw[he] at hLin
   exact ⟨hLin,hR⟩
 have hBounds:∀k,(Q k).I (fun x=>N x*N x)≤secondMomentConstant sup (d+1) lo hi*(m:K)*s∧
   (Q k).I (fun x=>pPow sup (d+1) (N x))≤higherMomentConstant sup (d+1) lo hi*(m:K)*s:=by
   intro k
   have hE:=recursive_actual_weighted_bound sup (d+1) M normal off (Q k) hAv (Trees k) s lo hi hs hlo hhi m u b part hPart hSub hDis hPvol hCvol
   have H:=weighted_multiplicity_moments sup (Q k) (d+1) N X w hN0 hX (fun _=>rfl) (hQN k) (hQw k) (hQNP k) C c B hC hc hBn hBound hE
   unfold secondMomentConstant higherMomentConstant
   unfold B at H
   exact ⟨by grind,by grind⟩
 have hOff:∀x,¬0<symmetricVolumeAt M A0 x→N x=0:=fun x h=>count_zero _ x (fun i hi=>h hi.2)
 have hSecond:=cutoff_bound P MC Q (fun x=>0<symmetricVolumeAt M A0 x) Cut (fun x=>N x*N x)
   (P.mul _ _ hN hN) (fun k=>(Q k).mul _ _ (hQN k) (hQN k)) (fun x=>R141L2.sq_nonneg _)
   (fun x hx=>by rw[hOff x hx];grind) _ (fun k=>(hBounds k).1)
 have hHigher:=cutoff_bound P MC Q (fun x=>0<symmetricVolumeAt M A0 x) Cut (fun x=>pPow sup (d+1) (N x))
   hNP hQNP (fun x=>pPow_nonneg sup _ _ (hN0 x)) (fun x hx=>by rw[hOff x hx,pPow_zero]) _ (fun k=>(hBounds k).2)
 have hOutside:∀x,¬A0 x→N x=F x:=by
   intro x hx
   have hN':N x=0:=count_zero _ x (fun i hi=>hx hi.1.1)
   have hF':F x=0:=count_zero _ x (fun i hi=>hx hi.1)
   rw[hN',hF']
 have hAE2:=AE.agree (fun x=>F x*F x) (fun x=>N x*N x) (P.mul _ _ hF hF) (P.mul _ _ hN hN)
   (fun x hx=>by
     rcases hx with h|h
     · rw[hOutside x h]
     · rw[hEq x h])
 have hAEP:=AE.agree (fun x=>pPow sup (d+1) (F x)) (fun x=>pPow sup (d+1) (N x)) hFP hNP
   (fun x hx=>by
     rcases hx with h|h
     · rw[hOutside x h]
     · rw[hEq x h])
 rw[hAE2,hAEP]
 exact ⟨hSecond,hHigher⟩
end R141CutoffMoments
#print axioms R141CutoffMoments.actual_separated_multiplicity_moments

