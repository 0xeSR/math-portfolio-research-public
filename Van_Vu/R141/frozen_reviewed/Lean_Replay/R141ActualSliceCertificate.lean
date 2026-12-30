import R141ClassNetIH
namespace R141ActualSliceCertificate
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem affine_inter_valid {d:Nat}(M:AffineVolumeModel d K)(A B:V (K:=K) d→Prop)(hA:M.valid A)(hB:M.valid B):
 M.valid (fun x=>A x∧B x):=by
 have h:=M.diff_valid A (fun x=>A x∧¬B x) hA (M.diff_valid _ _ hA hB)
 have he:(fun x=>A x∧¬(A x∧¬B x))=(fun x=>A x∧B x):=by funext x;apply propext;grind
 rwa[he] at h
theorem polar_dyadic_power_bound (d:Nat)(N Y C G c x:K)(hY:0<Y)
 (hC:0≤C)(_hG:0<G)(_hc:0<c)(hx:0<x)
 (hPol:power N (d+1)≤C*power Y d)(hYB:Y≤(G*c⁻¹*c⁻¹)*x⁻¹):
 power N (d+1)≤C*power (G*c⁻¹*c⁻¹) d*(power x d)⁻¹:=by
 have h:=power_monotone _ _ (Std.le_of_lt hY) hYB d
 rw[power_product,R141PositiveRoots.power_inverse x (by grind)] at h
 have hh:=OrderedRing.mul_le_mul_of_nonneg_left h hC
 exact Std.le_trans hPol (by grind)
theorem polar_multiplicity_constant_nonneg (d:Nat)(lo hi:K)(hlo:0<lo)(hhi:0<hi):0≤polarMultiplicityConstant d lo hi:=by
 unfold polarMultiplicityConstant
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 let h:=power (4:K) d*hi
 let b0:=lo*(power r d)⁻¹
 let u0:=power (2*r) d*h
 have hr:0<r:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ (by grind) _))
 have hh:0<h:=OrderedRing.mul_pos (R141PoissonAnalytic.power_positive _ (by grind) _) hhi
 have hb:0<b0:=OrderedRing.mul_pos hlo (Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ hr _))
 have hu:0<u0:=OrderedRing.mul_pos (R141PoissonAnalytic.power_positive _ (OrderedRing.mul_pos (by grind) hr) _) hh
 have hC:=constants_positive (K:=K) d
 have hP:0<power ((h*lo⁻¹)*u0) d:=R141PoissonAnalytic.power_positive _ (OrderedRing.mul_pos (OrderedRing.mul_pos hh (Field.IsOrdered.inv_pos_iff.mpr hlo)) hu) _
 have he:0<power (eConstant d) d*b0:=OrderedRing.mul_pos (R141PoissonAnalytic.power_positive _ hC.2.1 _) hb
 exact Std.le_of_lt (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hP hC.1) hC.2.2.2) (R141PoissonAnalytic.power_positive _ hC.2.2.1 _)) (Field.IsOrdered.inv_pos_iff.mpr he))
set_option maxHeartbeats 2000000 in
theorem actual_slice_net_certificate (sup:SupExists (K:=K)){A:Type}{d m:Nat}
 (M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(L:LinearVolume N)(V0:HorizontalVolume M N)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (z:K)(Rbox:K)(hRbox:0≤Rbox)(hBox:Box Rbox (Section (Body normal off) z))
 (x0:V (K:=K) d)(hx0:Section (Body normal off) z x0)
 (P:Volume (V (K:=K) d) K)
 (hValid:∀B,M.valid B→P.valid (indicator (fun y=>B y∧0<symmetricVolumeAt M (Section (Body normal off) z) y)))
 (hCenter:∀y,Section (Body normal off) z y→0<symmetricVolumeAt M (Section (Body normal off) z) y→Nonempty (CenteredSectionData M (Section (Body normal off) z) y))
 (hPolar:∀x,Body normal off x→0<symmetricVolumeAt N (Body normal off) x→Nonempty (PolarBodyData N normal (shiftOffsets normal off x)))
 (hCent:∀u a,0<M.vol (Capped (Section (Body normal off) z) u a)→Nonempty (VolumeCentroid M (Capped (Section (Body normal off) z) u a)))
 (u p:Fin m→V (K:=K) (d+1))(b:Fin m→K)(part:Fin m→V (K:=K) (d+1)→Prop)
 (hu:∀i,∃j,u i j≠0)(hp:∀i,Body normal off (p i))(hMin:∀i x,Body normal off x→dot (u i) (p i)≤dot (u i) x)
 (hPart:∀i,N.valid (part i))(hSub:∀i x,part i x→Capped (Body normal off) (u i) (b i) x)
 (hDis:∀i j x,i≠j→part i x→¬part j x)
 (s W lo hi C:K)(hs:0<s)(hW:0<W)(hlo:0<lo)(hhi:0<hi)
 (hPvol:∀i,lo*s≤N.vol (part i))(hCvol:∀i,N.vol (Capped (Body normal off) (u i) (b i))≤hi*s)
 (i j:Nat)
 (low high:Fin m→V (K:=K) (d+1))(hLow:∀l,Capped (Body normal off) (u l) (b l) (low l))(hHigh:∀l,Capped (Body normal off) (u l) (b l) (high l))
 (hNearLo:∀l,low l 0≤z-(coarseScale (K:=K) (d+1) 1*coarseScale (d+1) i*W))
 (hNearHi:∀l,z+(coarseScale (K:=K) (d+1) 1*coarseScale (d+1) i*W)≤high l 0)
 (hAreaLo:∀l,coarseScale (K:=K) (d+1) 1*(coarseScale (d+1) j*s*W⁻¹)≤M.vol (Section (Capped (Body normal off) (u l) (b l)) z))
 (hAreaHi:∀l,M.vol (Section (Capped (Body normal off) (u l) (b l)) z)≤coarseScale (d+1) j*s*W⁻¹)
 (hw:P.valid (fun y=>power (posRoot sup (denom (d+1)) (safeRatio s (fun y=>symmetricVolumeAt N (Body normal off) (joinV z y)) y)) 2))
 (hv:P.valid (fun y=>posRoot sup (denom d) (safeRatio (coarseScale (d+1) j*s*W⁻¹) (symmetricVolumeAt M (Section (Body normal off) z)) y)))
 (IH:GeneralSeparatedBound M P (fun a=>tailV (normal a)) (fun a=>off a+(normal a) 0*z)
   (fun y=>posRoot sup (denom d) (safeRatio (coarseScale (d+1) j*s*W⁻¹) (symmetricVolumeAt M (Section (Body normal off) z)) y))
   (fun y=>0<symmetricVolumeAt M (Section (Body normal off) z) y)
   (coarseScale (d+1) j*s*W⁻¹) (classPartMassConstant (K:=K) d) (bigMassConstant (K:=K) d) C):
 let X:=safeRatio s (fun y=>symmetricVolumeAt N (Body normal off) (joinV z y))
 let count:=countSet (K:=K) (fun l y=>Section (Capped (Body normal off) (u l) (b l)) z y∧0<symmetricVolumeAt M (Section (Body normal off) z) y)
 Nonempty (SliceNetCertificate sup P (d+1) i j (fun y=>power (posRoot sup (denom (d+1)) (X y)) 2) count (m:K)
   (liftConstant (K:=K) d) (classPolarBoundConstant d lo hi) C (coarseScale (d+1) j*s*W⁻¹) (power (97:K) d)):=by
 dsimp only
 classical
 let A0:=Body normal off
 let Az:=Section A0 z
 let nz:=fun a=>tailV (normal a)
 let bz:=fun a=>off a+(normal a) 0*z
 have hAz:Az=Body nz bz:=section_body_eq normal off z
 have hAzV:M.valid Az:=V0.section_valid A0 hAv z
 have hBody:M.valid (Body nz bz):=by rw[←hAz];exact hAzV
 let a:=coarseScale (K:=K) (d+1) j*s*W⁻¹
 let μ:=coarseScale (K:=K) (d+1) 1
 have ha:0<a:=OrderedRing.mul_pos (OrderedRing.mul_pos (coarse_positive _ _) hs) (Field.IsOrdered.inv_pos_iff.mpr hW)
 have hμ:0<μ:=coarse_positive _ _
 have hCent':∀u b,0<M.vol (Capped (Body nz bz) u b)→Nonempty (VolumeCentroid M (Capped (Body nz bz) u b)):=by
   intro u b h
   rw[←hAz] at h ⊢
   exact hCent u b h
 obtain ⟨E,bE,pE,hEcap,hEpoint,hEheight,hTestSym⟩:=general_scale_family_with_metadata sup M nz bz hBody Rbox hRbox (by rw[←hAz];exact hBox) x0 (by rw[←hAz];exact hx0) (μ*a) a (OrderedRing.mul_pos hμ ha) hCent'
 let pos:=fun y=>0<symmetricVolumeAt M Az y
 let X:=safeRatio s (fun y=>symmetricVolumeAt N A0 (joinV z y))
 let Y:=safeRatio a (symmetricVolumeAt M Az)
 let vv:=fun y=>posRoot sup (denom d) (Y y)
 let Dfull:=fun l=>Section (Capped A0 (u l) (b l)) z
 let D:=fun l y=>Dfull l y∧pos y
 let F:=fun l y=>E.big l y∧pos y
 have hDfull:∀l,M.valid (Dfull l):=fun l=>V0.section_valid _ (N.cap_valid _ hAv _ _) z
 have hDv:∀l,P.valid (indicator (D l)):=fun l=>hValid _ (hDfull l)
 have hFv:∀l,P.valid (indicator (F l)):=fun l=>hValid _ (E.big_valid l)
 let Q:=97^d
 have hQcast:(Q:K)=power (97:K) d:=by
   have h:=nat_power_cast (K:=K) 97 d
   have e:((97:Nat):K)=97:=by grind
   rw[e] at h
   exact h
 have hQL:∀p,(E.tests p).length≤Q:=fun p=>cast_length_bound _ _ (by rw[hQcast];exact E.test_count p)
 let g:=fun p (q:Fin (E.tests p).length)=>Classical.choose (hTestSym p ((E.tests p).get q) (List.get_mem _ _))
 have hg:∀p q,(E.tests p).get q (g p q)∧∀v,(E.tests p).get q (add (g p q) v)→(E.tests p).get q (sub (g p q) v):=fun p q=>Classical.choose_spec (hTestSym p ((E.tests p).get q) (List.get_mem _ _))
 let center:=fun (p:Fin E.m) (q:Fin Q)=>if h:q.val<(E.tests p).length then g p ⟨q.val,h⟩ else x0
 have hChoice:∀l,∃p:Fin E.m,∃q:Fin Q,∃h:q.val<(E.tests p).length,
   (∀y,(E.tests p).get ⟨q.val,h⟩ y→Dfull l y)∧(∀y,Dfull l y→E.big p y):=by
   intro l
   have he:Dfull l=Capped (Body nz bz) (tailV (u l)) (b l-(u l) 0*z):=by unfold Dfull;rw[section_cap_eq];change Capped Az (tailV (u l)) _ = _;rw[hAz]
   have hLo:μ*a≤M.vol (Capped (Body nz bz) (tailV (u l)) (b l-(u l) 0*z)):=by rw[←he];exact hAreaLo l
   have hHi:M.vol (Capped (Body nz bz) (tailV (u l)) (b l-(u l) 0*z))≤a:=by rw[←he];exact hAreaHi l
   obtain ⟨p,T,hT,hIn,hOut⟩:=E.cover _ _ hLo hHi
   obtain ⟨k,hk⟩:=List.mem_iff_get.mp hT
   let q:Fin Q:=⟨k.val,by have h:=k.isLt;have hh:=hQL p;omega⟩
   refine ⟨p,q,k.isLt,?_,?_⟩
   · intro y hy;rw[he];exact hIn y (by rw[←hk];exact hy)
   · intro y hy;apply hOut y;rw[←he];exact hy
 let assign:=fun l=>Classical.choose (hChoice l)
 let test:=fun l=>Classical.choose (Classical.choose_spec (hChoice l))
 have hSpec:=fun l=>Classical.choose_spec (Classical.choose_spec (hChoice l))
 have hAssigned:∀l,∃h:(test l).val<(E.tests (assign l)).length,
   (∀y,(E.tests (assign l)).get ⟨(test l).val,h⟩ y→Dfull l y)∧(∀y,Dfull l y→E.big (assign l) y):=hSpec
 have hCenterData:∀l, D l (center (assign l) (test l)) ∧ classTestMassConstant (K:=K) d*a≤symmetricVolumeAt M Az (center (assign l) (test l)):=by
   intro l
   obtain ⟨h,hIn,hOut⟩:=hAssigned l
   let k:Fin (E.tests (assign l)).length:=⟨(test l).val,h⟩
   let T:V (K:=K) d→Prop:=(E.tests (assign l)).get k
   have hC:center (assign l) (test l)=g (assign l) k:=by unfold center;rw[dif_pos h]
   have hVal:M.valid T:=E.test_valid _ _ (List.get_mem _ _)
   have hSubT:∀x,T x→Body nz bz x:=E.test_sub _ _ (List.get_mem _ _)
   have hG:=hg (assign l) k
   have hMass:=E.test_mass (assign l) T (List.get_mem _ _)
   have hSym:=test_center_symmetric_volume M nz bz hBody T hVal hSubT (g (assign l) k) hG.1 hG.2
   have hMass':classTestMassConstant (K:=K) d*a≤M.vol T:=by rw[general_test_mass_identity];exact hMass
   have hB:=Std.le_trans hMass' hSym
   rw[←hAz,←hC] at hB
   exact ⟨⟨hIn _ (by rw[hC];exact hG.1),Std.lt_of_lt_of_le (OrderedRing.mul_pos (class_test_constant_pos (K:=K) d) ha) hB⟩,hB⟩
 have hLiftAt:∀l y,D l y→
   0<symmetricVolumeAt N A0 (joinV z y)∧X y≤liftConstant (K:=K) d*(coarseScale (d+1) i*coarseScale (d+1) j)⁻¹*(Y y*Y y):=by
   intro l y hy
   have hSec:Az y:=hy.1.1
   have hPos:0<symmetricVolumeAt M Az y:=hy.2
   let C0:=Classical.choice (hCenter y hSec hPos)
   have hVol:0<M.vol (Dfull l):=Std.lt_of_lt_of_le (OrderedRing.mul_pos hμ ha) (hAreaLo l)
   have H:=actual_slice_point_lift_ratio sup M N V0 normal off hAv (u l) (b l) z y hy.1 (low l) (high l) (hLow l) (hHigh l) s W hs hW i j (hNearLo l) (hNearHi l) hVol (hAreaHi l) hPos C0
   obtain ⟨hWpos,hR⟩:=H
   refine ⟨hWpos,?_⟩
   unfold X Y safeRatio
   rw[if_pos hWpos,if_pos hPos]
   exact hR
 have hLift:∀y,0<countSet (K:=K) D y→X y≤liftConstant (K:=K) d*(coarseScale (d+1) i*coarseScale (d+1) j)⁻¹*(Y y*Y y):=by
   intro y hy
   have hSome:∃l,D l y:=by
     apply Classical.byContradiction
     intro hn
     have he:(fun l=>indicator (K:=K) (D l) y)=(fun _=>0):=by funext l;exact ind_eq_zero _ _ (fun hl=>hn ⟨l,hl⟩)
     unfold countSet at hy
     rw[he,sum_zero] at hy
     grind
   obtain ⟨l,hl⟩:=hSome
   exact (hLiftAt l y hl).2
 have hPolarPow:∀p q,(∃l,assign l=p∧test l=q)→
    power (countSet (K:=K) D (center p q)) (d+1)≤classPolarBoundConstant d lo hi*(power (coarseScale (d+1) i*coarseScale (d+1) j) d)⁻¹:=by
   intro pn qn h
   obtain ⟨l,hpE,hqE⟩:=h
   have hC:=hCenterData l
   rw[hpE,hqE] at hC
   let y:=center pn qn
   have hy:D l y:=hC.1
   have hLp:=hLiftAt l y hy
   have hXpos:0<X y:=safe_ratio_pos s hs _ y
   have hWpos:0<symmetricVolumeAt N A0 (joinV z y):=hLp.1
   let data:=Classical.choice (hPolar (joinV z y) hy.1.1 hWpos)
   have hPol:=actual_pointwise_polar_bound sup N L normal off hAv (joinV z y) hy.1.1 data u p b part hu hp hMin hPart hSub hDis s lo hi hs hlo hhi hPvol hCvol
   have he:countSet (K:=K) D y=countSet (K:=K) (fun l=>Capped A0 (u l) (b l)) (joinV z y):=by
     unfold countSet
     congr 1
     funext l
     have he:D l y=Capped A0 (u l) (b l) (joinV z y):=by apply propext;exact ⟨fun h=>h.1,fun h=>⟨h,hy.2⟩⟩
     unfold indicator
     rw[he]
   rw[←he] at hPol
   have hXY:X y=s*(symmetricVolumeAt N A0 (joinV z y))⁻¹:=by unfold X safeRatio;rw[if_pos hWpos]
   rw[←hXY] at hPol
   have hY:Y y=a*(symmetricVolumeAt M Az y)⁻¹:=by unfold Y safeRatio;rw[if_pos hy.2]
   have hBound:=hLp.2
   rw[hY] at hBound
   have hTestR:=test_ratio_bound a (symmetricVolumeAt M Az y) (classTestMassConstant (K:=K) d) (liftConstant (K:=K) d) _ ha (class_test_constant_pos (K:=K) d) (lift_constants_positive (K:=K) d).2.2 (OrderedRing.mul_pos (coarse_positive _ _) (coarse_positive _ _)) hC.2 (X y) hBound
   exact polar_dyadic_power_bound d _ _ _ _ _ _ hXpos (polar_multiplicity_constant_nonneg _ lo hi hlo hhi) (lift_constants_positive (K:=K) d).2.2 (class_test_constant_pos (K:=K) d) (OrderedRing.mul_pos (coarse_positive _ _) (coarse_positive _ _)) hPol hTestR
 let parts:=fun l y=>HalfShape nz bz (centroid (E.cent l)) y∧Capped (Body nz bz) (E.u l) (E.a l) y
 have hParts:∀l,M.valid (parts l):=fun l=>affine_inter_valid M _ _ (M.trans_valid _ _ (M.dilate_valid _ _ (by grind) (shape_valid M nz bz _ hBody))) (M.cap_valid _ hBody _ _)
 have hPartSub:∀l y,parts l y→Capped (Body nz bz) (E.u l) (bE l) y:=by intro l y hy;rw[←hEcap l];exact E.big_original l y hy.2
 have hPartLo:∀l,classPartMassConstant (K:=K) d*a≤M.vol (parts l):=fun l=>general_part_mass_bound d a _ (E.half_mass l)
 have hPartHi:∀l,M.vol (Capped (Body nz bz) (E.u l) (bE l))≤bigMassConstant (K:=K) d*a:=by intro l;rw[←hEcap l];exact E.big_mass l
 have hEF:F=(fun l y=>Capped (Body nz bz) (E.u l) (bE l) y∧pos y):=by funext l y;unfold F;rw[hEcap]
 have hLayers:∀k,energy P vv (layer F (assignmentLoad assign) k)≤C*a*layerMass (assignmentLoad assign) k:=by
   intro k
   rw[hEF]
   exact layer_energy_from_separated M P nz bz vv pos a _ _ C IH E.u bE parts hParts hPartSub (fun i j x hij => E.half_disjoint i j hij x) hPartLo hPartHi _ k
 refine ⟨{m:=m,n:=E.m,k:=Q,X:=X,Y:=Y,hX:=safe_ratio_pos s hs _,hY:=safe_ratio_pos a ha _,v:=vv,hW:=fun _=>rfl,hV:=fun _=>rfl,hw:=hw,hv:=hv,D:=D,E:=F,hD:=hDv,hE:=hFv,assign:=assign,test:=test,center:=center,cover:=?_,test_inside:=fun l=>(hCenterData l).1,count_eq:=rfl,mass_eq:=rfl,grid_count:=Std.le_of_eq hQcast,lift_ratio:=hLift,polar_power:=hPolarPow,lower_dimensional:=hLayers}⟩
 intro l y hy
 obtain ⟨h,hIn,hOut⟩:=hAssigned l
 exact ⟨hOut y hy.1,hy.2⟩
end R141ActualSliceCertificate
#print axioms R141ActualSliceCertificate.actual_slice_net_certificate

