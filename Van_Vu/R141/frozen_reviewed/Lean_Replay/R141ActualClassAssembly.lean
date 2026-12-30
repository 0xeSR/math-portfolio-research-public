import R141ActualSliceTags
namespace R141ActualClassAssembly
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem empty_slice_certificate (sup:SupExists (K:=K)){Ω:Type}(P:Volume Ω K)(n i j:Nat)
 (X Y:Ω→K)(hX:∀x,0<X x)(hY:∀x,0<Y x)
 (hw:P.valid (fun x=>power (posRoot sup (denom n) (X x)) 2))
 (hv:P.valid (fun x=>posRoot sup (denom (n-1)) (Y x)))
 (G H A a J:K)(hJ:0≤J):
 Nonempty (SliceNetCertificate sup P n i j (fun x=>power (posRoot sup (denom n) (X x)) 2) (fun _=>0) 0 G H A a J):=by
 refine ⟨{m:=0,n:=0,k:=0,X:=X,Y:=Y,hX:=hX,hY:=hY,v:=(fun x=>posRoot sup (denom (n-1)) (Y x)),hW:=(fun _=>rfl),hV:=(fun _=>rfl),hw:=hw,hv:=hv, D:=fun l=>Fin.elim0 l,E:=fun l=>Fin.elim0 l,hD:=fun l=>Fin.elim0 l,hE:=fun l=>Fin.elim0 l,assign:=fun l=>Fin.elim0 l,test:=fun l=>Fin.elim0 l,center:=fun l=>Fin.elim0 l, cover:=fun l=>Fin.elim0 l,test_inside:=fun l=>Fin.elim0 l,count_eq:=rfl,mass_eq:=by grind,grid_count:=by grind, lift_ratio:=?_,polar_power:=?_,lower_dimensional:=?_}⟩
 · intro x h;change (0:K)<0 at h;exact False.elim (Std.lt_irrefl h)
 · intro p;exact Fin.elim0 p
 · intro l
   have h:energy P (fun x=>posRoot sup (denom (n-1)) (Y x)) (fun _=>0)=0:=by
     unfold energy
     have e:(fun x=>posRoot sup (denom (n-1)) (Y x)*(0*0))=(fun _=>0):=by funext x;grind
     rw[e,I_zero P]
   change energy P _ (fun _=>0)≤A*a*0
   rw[h]
   grind
noncomputable def actualSelected {d m:Nat}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)
 (B:Fin m→V (K:=K) (d+1)→Prop)(low high:Fin m→V (K:=K) (d+1))(W s:K)(i j:Nat)(l:Fin m)(z:K):Prop:=
 low l 0<z∧z<high l 0∧0<M.vol (Section (B l) z)∧
 nearTag sup (d+1) (low l 0) (high l 0) z W=i∧areaTag sup (d+1) (M.vol (Section (B l) z)) W s=j
theorem selected_geometry {d m:Nat}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)
 (B:Fin m→V (K:=K) (d+1)→Prop)(low high:Fin m→V (K:=K) (d+1))(W s:K)(hW:0<W)(hs:0<s)
 (hWidth:∀l,high l 0-low l 0≤W)(hArea:∀l z,M.vol (Section (B l) z)≤s*W⁻¹)(i j:Nat)(l:Fin m)(z:K)
 (h:actualSelected sup M B low high W s i j l z):
 low l 0≤z-coarseScale (K:=K) (d+1) 1*coarseScale (d+1) i*W∧
 z+coarseScale (K:=K) (d+1) 1*coarseScale (d+1) i*W≤high l 0∧
 (z-low l 0≤coarseScale (K:=K) (d+1) i*W∨high l 0-z≤coarseScale (d+1) i*W)∧
 coarseScale (K:=K) (d+1) 1*(coarseScale (d+1) j*s*W⁻¹)≤M.vol (Section (B l) z)∧
 M.vol (Section (B l) z)≤coarseScale (d+1) j*s*W⁻¹:=by
 obtain ⟨hl,hh,ha,hi,hj⟩:=h
 have hN:=actual_near_tag_bounds sup (d+1) (by omega) (low l 0) (high l 0) z W hW hl hh (hWidth l)
 have hA:=actual_area_tag_bounds sup (d+1) (by omega) _ W s ha hW hs (hArea l z)
 dsimp only at hN hA
 rw[hi] at hN
 rw[hj] at hA
 exact ⟨hN.1,hN.2.1,hN.2.2,hA.1,hA.2⟩
set_option maxHeartbeats 2000000 in
theorem actual_class_slice_from_family (sup:SupExists (K:=K)){A:Type}{d m:Nat}
 (M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(L:LinearVolume N)(V0:HorizontalVolume M N)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (z:K)(Rbox:K)(hRbox:0≤Rbox)(hBox:Box Rbox (Section (Body normal off) z))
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
 (hWidth:∀l,high l 0-low l 0≤W)
 (hArea:∀l z,M.vol (Section (Capped (Body normal off) (u l) (b l)) z)≤s*W⁻¹)
 (hPoint:∀l,0<M.vol (Section (Capped (Body normal off) (u l) (b l)) z)→∃y,Section (Body normal off) z y)
 (hw:P.valid (fun y=>power (posRoot sup (denom (d+1)) (safeRatio s (fun y=>symmetricVolumeAt N (Body normal off) (joinV z y)) y)) 2))
 (hv:P.valid (fun y=>posRoot sup (denom d) (safeRatio (coarseScale (d+1) j*s*W⁻¹) (symmetricVolumeAt M (Section (Body normal off) z)) y)))
 (IH:GeneralSeparatedBound M P (fun a=>tailV (normal a)) (fun a=>off a+(normal a) 0*z)
   (fun y=>posRoot sup (denom d) (safeRatio (coarseScale (d+1) j*s*W⁻¹) (symmetricVolumeAt M (Section (Body normal off) z)) y))
   (fun y=>0<symmetricVolumeAt M (Section (Body normal off) z) y)
   (coarseScale (d+1) j*s*W⁻¹) (classPartMassConstant (K:=K) d) (bigMassConstant (K:=K) d) C):
 let B:=fun l=>Capped (Body normal off) (u l) (b l)
 let S:=actualSelected sup M B low high W s i j
 let X:=safeRatio s (fun y=>symmetricVolumeAt N (Body normal off) (joinV z y))
 let count:=countSet (K:=K) (fun l y=>S l z∧Section (B l) z y∧0<symmetricVolumeAt M (Section (Body normal off) z) y)
 Nonempty (SliceNetCertificate sup P (d+1) i j (fun y=>power (posRoot sup (denom (d+1)) (X y)) 2) count (countSet S z)
   (liftConstant (K:=K) d) (classPolarBoundConstant d lo hi) C (coarseScale (d+1) j*s*W⁻¹) (power (97:K) d)):=by
 dsimp only
 classical
 let B:=fun l=>Capped (Body normal off) (u l) (b l)
 let S:=actualSelected sup M B low high W s i j
 let T:=activeList (fun l=>S l z)
 let f:=fun l:Fin T.length=>T.get l
 have hf:∀l,S (f l) z:=fun l=>(active_list_mem (fun t=>S t z) (f l)).mp (List.get_mem T l)
 have hInj:∀a b,f a=f b→a=b:=fun a b=>nodup_get_injective T (active_list_nodup _) a b
 have hMass:(T.length:K)=countSet (K:=K) S z:=active_count_set S z
 have hCount:(countSet (K:=K) (fun (l:Fin T.length) y=>Section (B (f l)) z y∧0<symmetricVolumeAt M (Section (Body normal off) z) y))=
   countSet (K:=K) (fun l y=>S l z∧Section (B l) z y∧0<symmetricVolumeAt M (Section (Body normal off) z) y):=by
   funext y;exact nested_active_count (fun l=>S l z) (fun l y=>Section (B l) z y∧0<symmetricVolumeAt M (Section (Body normal off) z) y) y
 by_cases hT:T.length=0
 · have hm:(T.length:K)=0:=by rw[hT];grind
   have hC:countSet (K:=K) (fun l y=>S l z∧Section (B l) z y∧0<symmetricVolumeAt M (Section (Body normal off) z) y)=(fun _=>0):=by
     rw[←hCount]
     funext y
     unfold countSet
     have he:(fun l:Fin T.length=>indicator (K:=K) (fun y=>Section (B (f l)) z y∧0<symmetricVolumeAt M (Section (Body normal off) z) y) y)=(fun _=>0):=by funext l;have h:=l.isLt;omega
     rw[he,sum_zero]
   have hh:=empty_slice_certificate sup P (d+1) i j _ _ (safe_ratio_pos s hs _) (safe_ratio_pos _ (OrderedRing.mul_pos (OrderedRing.mul_pos (coarse_positive _ _) hs) (Field.IsOrdered.inv_pos_iff.mpr hW)) _) hw hv
      (liftConstant (K:=K) d) (classPolarBoundConstant d lo hi) C (coarseScale (d+1) j*s*W⁻¹) (power (97:K) d) (Std.le_of_lt (power_positive _ (by grind) _))
   rw[hMass] at hm
   change Nonempty (SliceNetCertificate sup P (d+1) i j _ (countSet (K:=K) (fun l y=>S l z∧Section (B l) z y∧0<symmetricVolumeAt M (Section (Body normal off) z) y)) (countSet S z) _ _ _ _ _)
   rw[hC,hm]
   exact hh
 · let f0:Fin T.length:=⟨0,by omega⟩
   have hh:=hf f0
   have hPositive:0<M.vol (Section (B (f f0)) z):=hh.2.2.1
   obtain ⟨x0,hx0⟩:=hPoint (f f0) hPositive
   have hGeom:∀l,low (f l) 0≤z-coarseScale (K:=K) (d+1) 1*coarseScale (d+1) i*W∧
     z+coarseScale (K:=K) (d+1) 1*coarseScale (d+1) i*W≤high (f l) 0∧
     (z-low (f l) 0≤coarseScale (K:=K) (d+1) i*W∨high (f l) 0-z≤coarseScale (d+1) i*W)∧
     coarseScale (K:=K) (d+1) 1*(coarseScale (d+1) j*s*W⁻¹)≤M.vol (Section (B (f l)) z)∧
     M.vol (Section (B (f l)) z)≤coarseScale (d+1) j*s*W⁻¹:=fun l=>selected_geometry sup M B low high W s hW hs hWidth hArea i j (f l) z (hf l)
   have H:=actual_slice_net_certificate sup M N L V0 normal off hAv z Rbox hRbox hBox x0 hx0 P hValid hCenter hPolar hCent
     (fun l=>u (f l)) (fun l=>p (f l)) (fun l=>b (f l)) (fun l=>part (f l))
     (fun l=>hu _) (fun l=>hp _) (fun l x=>hMin _ x) (fun l=>hPart _) (fun l x=>hSub _ x)
     (fun a b x hab=>hDis _ _ x (fun he=>hab (hInj a b he))) s W lo hi C hs hW hlo hhi
     (fun l=>hPvol _) (fun l=>hCvol _) i j (fun l=>low (f l)) (fun l=>high (f l))
     (fun l=>hLow _) (fun l=>hHigh _) (fun l=>(hGeom l).1) (fun l=>(hGeom l).2.1)
     (fun l=>(hGeom l).2.2.2.1) (fun l=>(hGeom l).2.2.2.2) hw hv IH
   dsimp only at H
   change Nonempty (SliceNetCertificate sup P (d+1) i j _ (countSet (K:=K) (fun l y=>S l z∧Section (B l) z y∧0<symmetricVolumeAt M (Section (Body normal off) z) y)) (countSet S z) _ _ _ _ _)
   rw[←hCount,←hMass]
   exact H
end R141ActualClassAssembly
#print axioms R141ActualClassAssembly.actual_class_slice_from_family

