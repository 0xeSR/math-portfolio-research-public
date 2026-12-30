import R141CapBoundaryAgreement
namespace R141GeneralWeightedStep
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem nonzero_cap_representation (sup:SupExists (K:=K)){A:Type}{d:Nat}
 (N:AffineVolumeModel (d+1) K)(normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (R:K)(hR:0≤R)(hBox:Box R (Body normal off))(u:V (K:=K) (d+1))(b:K)(hVol:0<N.vol (Capped (Body normal off) u b)):
 ∃v:V (K:=K) (d+1),∃c:K,(∃j,v j≠0)∧Capped (Body normal off) v c=Capped (Body normal off) u b:=by
 by_cases hu:∃j,u j≠0
 · exact ⟨u,b,hu,rfl⟩
 · have hu0:∀j,u j=0:=fun j=>by apply Classical.byContradiction;intro h;exact hu ⟨j,h⟩
   have hDot:∀x:V (K:=K) (d+1),dot u x=0:=by
     intro x
     unfold dot
     have he:(fun i=>u i*x i)=(fun _=>0):=by funext i;rw[hu0 i];grind
     rw[he,sum_zero]
   obtain ⟨g,hg⟩:=positive_volume_nonempty N _ (N.cap_valid _ hAv _ _) hVol
   have hB:0≤b:=by have h:=hg.2;rw[hDot] at h;exact h
   obtain ⟨p,hp,hMax⟩:=body_support_max sup normal off g (unitV 0) R hR hBox hg.1
   refine ⟨unitV 0,dot (unitV 0) p,⟨0,?_⟩,?_⟩
   · unfold unitV;rw[if_pos rfl];grind
   · funext x;apply propext
     exact ⟨fun h=>⟨h.1,by rw[hDot];exact hB⟩,fun h=>⟨h.1,hMax x h.1⟩⟩
noncomputable def scaleFactor (d:Nat)(hi:K):K:=1+4*hi*(power (2:K)⁻¹ d*power (2:K)⁻¹ (denom (d+1)))⁻¹
theorem scale_factor_bounds (d:Nat)(hi:K)(hhi:0<hi):
 1≤scaleFactor d hi∧0<scaleFactor d hi∧
 hi*(scaleFactor d hi)⁻¹≤power (2:K)⁻¹ d*power (2:K)⁻¹ (denom (d+1))/4:=by
 let k:=power (2:K)⁻¹ d*power (2:K)⁻¹ (denom (d+1))
 have hk:0<k:=OrderedRing.mul_pos (power_positive _ (by grind) _) (power_positive _ (by grind) _)
 have hki:0<k⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hk
 have hP:0<4*hi*k⁻¹:=OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) hhi) hki
 let T:=scaleFactor d hi
 have hT:T=1+4*hi*k⁻¹:=rfl
 have hT1:1≤T:=by grind
 have hTpos:0<T:=by grind
 have hU:4*hi*k⁻¹≤T:=by grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hU (show 0≤k/4 by grind)
 have hn:k≠0:=by grind
 have he:4*hi*k⁻¹*(k/4)=hi:=by grind
 rw[he] at h1
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hTpos))
 have hTn:T≠0:=by grind
 have he':T*(k/4)*T⁻¹=k/4:=by grind
 rw[he'] at h2
 exact ⟨hT1,hTpos,h2⟩
theorem actual_weight_scale_mono (sup:SupExists (K:=K)){d:Nat}(M:AffineVolumeModel d K)(B:V (K:=K) d→Prop)(s t:K)(hs:0<s)(hst:s≤t):
 ∀x,actualWeight sup M B s x≤actualWeight sup M B t x:=by
 intro x
 unfold actualWeight
 have hX:=safe_ratio_pos s hs (symmetricVolumeAt M B) x
 apply root_mono sup _ (denom_pos _) _ _ hX
 unfold safeRatio
 split <;> rename_i h
 · exact OrderedRing.mul_le_mul_of_nonneg_right hst (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt h))
 · exact Std.le_refl _
noncomputable def stepConstant (sup:SupExists (K:=K))(d:Nat)(lo hi C:K):K:=
 let T:=scaleFactor d hi
 160*posRoot sup (denom (d+1)) (groupRangeConstant (d+1) (hi*T⁻¹))*
 classConstant sup (d+1) (liftConstant (K:=K) d) (classPolarBoundConstant d (lo*T⁻¹) (hi*T⁻¹)) C (power (97:K) d)*T
structure GeneralStepData {A:Type}{d:Nat}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)
 (N:AffineVolumeModel (d+1) K)(normal:A→V (K:=K) (d+1))(off:A→K)
 (P:Volume (V (K:=K) (d+1)) K)(t C:K) where
 L:LinearVolume N
 horizontal:HorizontalVolume M N
 monotone:MonotoneVolume P
 Q:Volume K K
 vertical:VerticalVolume Q
 R:K→Volume (V (K:=K) d) K
 radius:K
 radius_pos:0<radius
 box:Box radius (Body normal off)
 flat:∀B,N.valid B→(∃z,∀x,B x→x 0=z)→N.vol B=0
 cube:PositiveCubeVolume M
 ae:HyperplaneAE P
 weight_valid:∀s,0<s→P.valid (actualWeight sup N (Body normal off) s)
 count_valid:∀m (u:Fin m→V (K:=K) (d+1))(b:Fin m→K),
   P.valid (countSet (K:=K) (fun l x=>Capped (Body normal off) (u l) (b l) x∧0<symmetricVolumeAt N (Body normal off) x))
 models:∀W,0<W→SliceModelFamily sup M N normal off R t W C
 measures:∀W,0<W→ActualClassMeasure sup M N normal off P Q R t W
set_option maxHeartbeats 4000000 in
theorem arbitrary_scale_separated_step (sup:SupExists (K:=K)){A:Type}{d:Nat}
 (M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (P:Volume (V (K:=K) (d+1)) K)(s lo hi C:K)(hs:0<s)(hlo:0<lo)(hhi:0<hi)(hC:0≤C)
 (data:GeneralStepData sup M N normal off P (scaleFactor d hi*s) C):
 GeneralSeparatedBound N P normal off (actualWeight sup N (Body normal off) s)
   (fun x=>0<symmetricVolumeAt N (Body normal off) x) s lo hi (stepConstant sup d lo hi C):=by
 intro m u b part hPart hSub hDis hPvol hCvol
 classical
 let A0:=Body normal off
 let T:=scaleFactor d hi
 let t:=T*s
 let l:=lo*T⁻¹
 let h:=hi*T⁻¹
 have H:=scale_factor_bounds d hi hhi
 have hT:0<T:=H.2.1
 have hTi:0<T⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hT
 have ht:0<t:=OrderedRing.mul_pos hT hs
 have hl:0<l:=OrderedRing.mul_pos hlo hTi
 have hh:0<h:=OrderedRing.mul_pos hhi hTi
 have hSmall:h≤power (2:K)⁻¹ d*power (2:K)⁻¹ (denom (d+1))/4:=H.2.2
 have hST:s≤t:=by have h:=OrderedRing.mul_le_mul_of_nonneg_right H.1 (show 0≤s by grind);unfold t T;grind
 have hTn:T≠0:=by grind
 have hL:l*t=lo*s:=by unfold l t;grind
 have hH:h*t=hi*s:=by unfold h t;grind
 have hPositive:∀i,0<N.vol (Capped A0 (u i) (b i)):=by
   intro i
   have hV:=N.mono _ _ (hPart i) (N.cap_valid _ hAv _ _) (hSub i)
   exact Std.lt_of_lt_of_le (OrderedRing.mul_pos hlo hs) (Std.le_trans (hPvol i) hV)
 have rep:=fun i=>nonzero_cap_representation sup N normal off hAv data.radius (Std.le_of_lt data.radius_pos) data.box (u i) (b i) (hPositive i)
 let v:=fun i=>Classical.choose (rep i)
 let a:=fun i=>Classical.choose (Classical.choose_spec (rep i))
 have hRep:∀i,(∃j,v i j≠0)∧Capped A0 (v i) (a i)=Capped A0 (u i) (b i):=fun i=>Classical.choose_spec (Classical.choose_spec (rep i))
 have hPosV:∀i,0<N.vol (Capped A0 (v i) (a i)):=by intro i;rw[(hRep i).2];exact hPositive i
 have hMinExists:∀i,∃p,A0 p∧∀x,A0 x→dot (v i) p≤dot (v i) x:=by
   intro i
   obtain ⟨g,hg⟩:=positive_volume_nonempty N _ (N.cap_valid _ hAv _ _) (hPosV i)
   exact body_support_min sup normal off g (v i) data.radius (Std.le_of_lt data.radius_pos) data.box hg.1
 let p:=fun i=>Classical.choose (hMinExists i)
 have hp:∀i,A0 (p i)∧∀x,A0 x→dot (v i) (p i)≤dot (v i) x:=fun i=>Classical.choose_spec (hMinExists i)
 let ext:=fun i=>Classical.choice (actual_cap_extrema sup N normal off hAv data.radius (Std.le_of_lt data.radius_pos) data.box data.flat (v i) (a i) (hPosV i))
 let low:=fun i=>(ext i).low
 let high:=fun i=>(ext i).high
 let W:=2*data.radius
 have hW:0<W:=OrderedRing.mul_pos (by grind) data.radius_pos
 have hWidth:∀i,0<high i 0-low i 0∧high i 0-low i 0≤W:=by
   intro i
   have h1:=data.box (low i) (ext i).low_mem.1 0
   have h2:=data.box (high i) (ext i).high_mem.1 0
   exact ⟨(ext i).width_pos,by unfold W;unfold Bound at h1 h2;grind⟩
 have hCvolV:∀i,N.vol (Capped A0 (v i) (a i))≤h*t:=by intro i;rw[(hRep i).2,hH];exact hCvol i
 have hPvolV:∀i,l*t≤N.vol (part i):=by intro i;rw[hL];exact hPvol i
 have hSubV:∀i x,part i x→Capped A0 (v i) (a i) x:=by intro i x hx;rw[(hRep i).2];exact hSub i x hx
 let Model:=data.models W hW
 let w:=actualWeight sup N A0 s
 let w':=actualWeight sup N A0 t
 let F:=countSet (K:=K) (fun i x=>Capped A0 (v i) (a i) x∧0<symmetricVolumeAt N A0 x)
 let F0:=countSet (K:=K) (fun i x=>Capped A0 (u i) (b i) x∧0<symmetricVolumeAt N A0 x)
 let G:=tagTotal (K:=K) (actualActive M (fun i=>Capped A0 (v i) (a i)) A0 low high)
 have hF:P.valid F:=data.count_valid _ _ _
 have hG:P.valid G:=(data.measures W hW).full_valid _ _ _ _ _
 have hw:P.valid w:=data.weight_valid _ hs
 have hw':P.valid w':=data.weight_valid _ ht
 have hF0:F0=F:=by
   unfold F0 F
   congr 1
   funext i
   rw[(hRep i).2]
 have hMono:energy P w F≤energy P w' F:=by
   unfold energy
   apply P.monotone _ _ (P.mul _ _ hw (P.mul _ _ hF hF)) (P.mul _ _ hw' (P.mul _ _ hF hF))
   intro x
   exact OrderedRing.mul_le_mul_of_nonneg_right (actual_weight_scale_mono sup N A0 s t hs hST x) (R141L2.sq_nonneg _)
 have hBound:=actual_weighted_step sup M N data.L data.horizontal normal off hAv P data.monotone data.Q data.vertical data.R v p a part
   (fun i=>(hRep i).1) (fun i=>(hp i).1) (fun i=>(hp i).2) hPart hSubV hDis t W l h C ht hW hl hh hC hSmall
   hPvolV hCvolV low high (fun i=>(ext i).low_mem) (fun i=>(ext i).high_mem)
   (fun i=>(ext i).lower) (fun i=>(ext i).upper) hWidth data.models data.measures hw'
   (actual_active_ambient_positive sup M N data.horizontal normal off hAv v a low high (fun i=>(ext i).low_mem) (fun i=>(ext i).high_mem) Model.centered)
 have hAE:=cap_boundary_energy_agreement sup M N data.horizontal normal off hAv P data.ae data.cube v a (fun i=>(hRep i).1) low high
   (fun i=>(ext i).low_mem) (fun i=>(ext i).high_mem) (fun i=>(ext i).lower) (fun i=>(ext i).upper) Model.centered Model.polar w' hw' hF hG
 change energy P w' F=energy P w' G at hAE
 rw[hAE] at hMono
 have hFin:=Std.le_trans hMono hBound
 change energy P w F0≤stepConstant sup d lo hi C*s*(m:K)
 rw[hF0]
 unfold stepConstant
 change energy P w F≤(160*posRoot sup (denom (d+1)) (groupRangeConstant (d+1) h)*classConstant sup (d+1) (liftConstant (K:=K) d) (classPolarBoundConstant d l h) C (power (97:K) d)*T)*s*(m:K)
 unfold t at hFin
 grind
end R141GeneralWeightedStep
#print axioms R141GeneralWeightedStep.arbitrary_scale_separated_step

