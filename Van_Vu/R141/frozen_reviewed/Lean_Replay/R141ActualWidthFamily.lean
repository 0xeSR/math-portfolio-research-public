import R141ActualClassAssembly
namespace R141ActualWidthFamily
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def actualActive {d m:Nat}(M:AffineVolumeModel d K)(B:Fin m→V (K:=K) (d+1)→Prop)
 (A:V (K:=K) (d+1)→Prop)(low high:Fin m→V (K:=K) (d+1))(x:V (K:=K) (d+1))(l:Fin m):Prop:=
 low l 0<x 0∧x 0<high l 0∧0<M.vol (Section (B l) (x 0))∧B l x∧0<symmetricVolumeAt M (Section A (x 0)) (tailV x)
noncomputable def actualFirst {d m:Nat}(sup:SupExists (K:=K))(low high:Fin m→V (K:=K) (d+1))(W:K)(x:V (K:=K) (d+1))(l:Fin m):Nat:=
 nearTag sup (d+1) (low l 0) (high l 0) (x 0) W
noncomputable def actualSecond {d m:Nat}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)(B:Fin m→V (K:=K) (d+1)→Prop)
 (W s:K)(x:V (K:=K) (d+1))(l:Fin m):Nat:=areaTag sup (d+1) (M.vol (Section (B l) (x 0))) W s
theorem actual_class_count {d m:Nat}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)(B:Fin m→V (K:=K) (d+1)→Prop)
 (A:V (K:=K) (d+1)→Prop)(low high:Fin m→V (K:=K) (d+1))(W s:K)(i j:Nat)(z:K)(y:V (K:=K) d):
 tagClass (K:=K) (actualActive M B A low high) (actualFirst sup low high W) (actualSecond sup M B W s) i j (joinV z y)=
 countSet (K:=K) (fun l y=>actualSelected sup M B low high W s i j l z∧Section (B l) z y∧0<symmetricVolumeAt M (Section A z) y) y:=by
 unfold tagClass countSet
 congr 1
 funext l
 unfold indicator
 have hTail:tailV (joinV z y)=y:=by funext i;rfl
 have h:(actualActive M B A low high (joinV z y) l∧actualFirst sup low high W (joinV z y) l=i∧actualSecond sup M B W s (joinV z y) l=j)=
   (actualSelected sup M B low high W s i j l z∧Section (B l) z y∧0<symmetricVolumeAt M (Section A z) y):=by
   unfold actualActive actualFirst actualSecond actualSelected
   rw[join_head,hTail]
   unfold Section
   apply propext
   grind
 rw[h]
structure SliceModelFamily {A:Type}{d:Nat}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)
 (N:AffineVolumeModel (d+1) K)(normal:A→V (K:=K) (d+1))(off:A→K)(R:K→Volume (V (K:=K) d) K)(s W C:K) where
 radius:K
 radius_nonneg:0≤radius
 box:∀z,Box radius (Section (Body normal off) z)
 indicator_valid:∀z B,M.valid B→(R z).valid (indicator (fun y=>B y∧0<symmetricVolumeAt M (Section (Body normal off) z) y))
 centered:∀z y,Section (Body normal off) z y→0<symmetricVolumeAt M (Section (Body normal off) z) y→Nonempty (CenteredSectionData M (Section (Body normal off) z) y)
 polar:∀x,Body normal off x→0<symmetricVolumeAt N (Body normal off) x→Nonempty (PolarBodyData N normal (shiftOffsets normal off x))
 centroid:∀z u a,0<M.vol (Capped (Section (Body normal off) z) u a)→Nonempty (VolumeCentroid M (Capped (Section (Body normal off) z) u a))
 point:∀z u a,0<M.vol (Section (Capped (Body normal off) u a) z)→∃y,Section (Body normal off) z y
 weight_valid:∀z,(R z).valid (fun y=>power (posRoot sup (denom (d+1)) (safeRatio s (fun y=>symmetricVolumeAt N (Body normal off) (joinV z y)) y)) 2)
 subweight_valid:∀z j,(R z).valid (fun y=>posRoot sup (denom d) (safeRatio (coarseScale (d+1) j*s*W⁻¹) (symmetricVolumeAt M (Section (Body normal off) z)) y))
 induction:∀z j,GeneralSeparatedBound M (R z) (fun a=>tailV (normal a)) (fun a=>off a+(normal a) 0*z)
   (fun y=>posRoot sup (denom d) (safeRatio (coarseScale (d+1) j*s*W⁻¹) (symmetricVolumeAt M (Section (Body normal off) z)) y))
   (fun y=>0<symmetricVolumeAt M (Section (Body normal off) z) y)
   (coarseScale (d+1) j*s*W⁻¹) (classPartMassConstant (K:=K) d) (bigMassConstant (K:=K) d) C
set_option maxHeartbeats 2000000 in
theorem actual_width_family_certificate (sup:SupExists (K:=K)){A:Type}{d m:Nat}
 (M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(L:LinearVolume N)(V0:HorizontalVolume M N)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (P:Volume (V (K:=K) (d+1)) K)(MC:MonotoneVolume P)(Q:Volume K K)(VV:VerticalVolume Q)(R:K→Volume (V (K:=K) d) K)
 (u p:Fin m→V (K:=K) (d+1))(b:Fin m→K)(part:Fin m→V (K:=K) (d+1)→Prop)
 (hu:∀i,∃j,u i j≠0)(hp:∀i,Body normal off (p i))(hMin:∀i x,Body normal off x→dot (u i) (p i)≤dot (u i) x)
 (hPart:∀i,N.valid (part i))(hSub:∀i x,part i x→Capped (Body normal off) (u i) (b i) x)
 (hDis:∀i j x,i≠j→part i x→¬part j x)
 (s W lo hi C:K)(hs:0<s)(hW:0<W)(hlo:0<lo)(hhi:0<hi)
 (hPvol:∀i,lo*s≤N.vol (part i))(hCvol:∀i,N.vol (Capped (Body normal off) (u i) (b i))≤hi*s)
 (low high:Fin m→V (K:=K) (d+1))(hLow:∀l,Capped (Body normal off) (u l) (b l) (low l))(hHigh:∀l,Capped (Body normal off) (u l) (b l) (high l))
 (hWidth:∀l,high l 0-low l 0≤W)
 (hArea:∀l z,M.vol (Section (Capped (Body normal off) (u l) (b l)) z)≤s*W⁻¹)
 (model:SliceModelFamily sup M N normal off R s W C)
 (hFull:P.valid (tagTotal (K:=K) (actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high)))
 (hClass:∀i j,P.valid (tagClass (K:=K) (actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high)
   (actualFirst sup low high W) (actualSecond sup M (fun l=>Capped (Body normal off) (u l) (b l)) W s) i j))
 (hSelected:∀i j l,Q.valid (indicator (actualSelected sup M (fun l=>Capped (Body normal off) (u l) (b l)) low high W s i j l)))
 (hFib:∀i j,FiberIntegral P Q R (fun x=>power (posRoot sup (denom (d+1)) (safeRatio s (symmetricVolumeAt N (Body normal off)) x)) 2*
   (tagClass (K:=K) (actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high) (actualFirst sup low high W) (actualSecond sup M (fun l=>Capped (Body normal off) (u l) (b l)) W s) i j x*
    tagClass (K:=K) (actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high) (actualFirst sup low high W) (actualSecond sup M (fun l=>Capped (Body normal off) (u l) (b l)) W s) i j x))):
 let Wt:=fun x=>power (posRoot sup (denom (d+1)) (safeRatio s (symmetricVolumeAt N (Body normal off)) x)) 2
 let B:=fun l=>Capped (Body normal off) (u l) (b l)
 Nonempty (WidthFamilyCertificate sup P Wt (tagTotal (K:=K) (actualActive M B (Body normal off) low high)) (fun l=>low l 0) (fun l=>high l 0) W s (d+1)
   (liftConstant (K:=K) d) (classPolarBoundConstant d lo hi) C (power (97:K) d)):=by
 dsimp only
 let B:=fun l=>Capped (Body normal off) (u l) (b l)
 let A0:=Body normal off
 let Wt:=fun x=>power (posRoot sup (denom (d+1)) (safeRatio s (symmetricVolumeAt N A0) x)) 2
 refine ⟨{MC:=MC,active:=actualActive M B A0 low high,first:=actualFirst sup low high W,second:=actualSecond sup M B W s,total_eq:=rfl,full_valid:=hFull,class_valid:=hClass,classes:=?_}⟩
 intro i j
 refine {Q:=Q,VV:=VV,R:=R,fib:=hFib i j,selected:=actualSelected sup M B low high W s i j,selected_valid:=hSelected i j,near_end:=?_,slices:=?_}
 · intro l z hz
   have hGeom:=selected_geometry sup M B low high W s hW hs hWidth hArea i j l z hz
   exact ⟨Std.le_of_lt hz.1,Std.le_of_lt hz.2.1,hGeom.2.2.1⟩
 · intro z
   have H:=actual_class_slice_from_family sup M N L V0 normal off hAv z model.radius model.radius_nonneg (model.box z) (R z)
     (model.indicator_valid z) (model.centered z) model.polar (model.centroid z) u p b part hu hp hMin hPart hSub hDis s W lo hi C hs hW hlo hhi
     hPvol hCvol i j low high hLow hHigh hWidth hArea (fun l=>model.point z (u l) (b l)) (model.weight_valid z) (model.subweight_valid z j) (model.induction z j)
   have hEq:(fun y=>tagClass (K:=K) (actualActive M B A0 low high) (actualFirst sup low high W) (actualSecond sup M B W s) i j (joinV z y))=
     countSet (K:=K) (fun l y=>actualSelected sup M B low high W s i j l z∧Section (B l) z y∧0<symmetricVolumeAt M (Section A0 z) y):=by
       funext y;exact actual_class_count sup M B A0 low high W s i j z y
   rw[hEq]
   exact Classical.choice H
end R141ActualWidthFamily
#print axioms R141ActualWidthFamily.actual_width_family_certificate

