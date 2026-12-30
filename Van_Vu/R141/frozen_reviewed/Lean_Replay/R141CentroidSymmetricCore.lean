
import R141CentroidOutline
namespace R141CentroidOutline
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked R141Admissible R141HullContinuity R141WetUpper R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def DifferenceSet {d:Nat}(C:V (K:=K) d→Prop)(x:V (K:=K) d):Prop:=∃y z,C y∧C z∧x=sub y z
theorem shape_convex {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(g:V (K:=K) d):
 Convex (Shape normal off g):=by
 intro x y t ht ht1 hx hy a
 have hX:=hx a
 have hY:=hy a
 rw[dot_mix]
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hX.1 ht
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hY.1 (show 0≤1-t by grind)
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left hX.2 ht
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left hY.2 (show 0≤1-t by grind)
 grind
theorem centroid_symmetric_core {A:Type}{d:Nat}(M:AffineVolumeModel d K)
 (normal:A→V (K:=K) d)(off:A→K)(hBody:M.valid (Body normal off))
 (D:VolumeCentroid M (Body normal off))(hVol:0<M.vol (Body normal off)):
 let g:=centroid D
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 let S:=Shape normal off g
 Body normal off g∧M.valid S∧Symmetric S∧Convex S∧
 M.vol S≤M.vol (Body normal off)∧M.vol (Body normal off)≤power r d*M.vol S∧
 (∀x,DifferenceSet (Body normal off) x→DilSet (2*r) S x):=by
 let g:=centroid D
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 let S:=Shape normal off g
 have hr:0<r:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) d))
 obtain ⟨hg,ho⟩:=centroid_outlined D hBody (body_convex normal off) hVol normal off (fun _ h=>h)
 have hs:M.valid S:=shape_valid M normal off g hBody
 have hSym:Symmetric S:=shape_symmetric normal off g
 have hCon:Convex S:=shape_convex normal off g
 have hT:=M.trans_valid g S hs
 have hSub:∀x,TransSet g S x→Body normal off x:=by
   intro x hx;obtain ⟨y,hy,rfl⟩:=hx
   exact ((shape_actual_symmetry normal off g y).mp hy).1
 have hLo:=M.mono _ _ hT hBody hSub
 rw[M.trans g S hs] at hLo
 have hD:=M.dilate_valid r S (by grind) hs
 have hT2:=M.trans_valid g _ hD
 have hHi:=M.mono _ _ hBody hT2 (fun x hx=>outlined_in_dilate normal off g x r hr (ho x hx))
 rw[M.trans g _ hD,M.dilate _ _ (by grind) hs] at hHi
 refine ⟨hg,hs,hSym,hCon,hLo,hHi,?_⟩
 intro x hx
 obtain ⟨y,z,hy,hz,rfl⟩:=hx
 obtain ⟨u0,⟨u,hu,rfl⟩,hey⟩:=outlined_in_dilate normal off g y r hr (ho y hy)
 obtain ⟨v0,⟨v,hv,rfl⟩,hez⟩:=outlined_in_dilate normal off g z r hr (ho z hz)
 let w:=mix (2:K)⁻¹ u (neg v)
 have hw:S w:=hCon _ _ _ (Field.IsOrdered.inv_nonneg_iff.mpr (by grind)) (by grind) hu (hSym v hv)
 refine ⟨w,hw,?_⟩
 rw[hey,hez]
 funext i
 unfold w mix add sub scale neg
 grind
theorem centroid_difference_volume {A:Type}{d:Nat}(M:AffineVolumeModel d K)
 (normal:A→V (K:=K) d)(off:A→K)(hBody:M.valid (Body normal off))
 (D:VolumeCentroid M (Body normal off))(hVol:0<M.vol (Body normal off))
 (hDiff:M.valid (DifferenceSet (Body normal off))):
 M.vol (DifferenceSet (Body normal off))≤power (2*(2*(power (2:K)⁻¹ d)⁻¹)) d*M.vol (Body normal off):=by
 let g:=centroid D
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 let S:=Shape normal off g
 have hr:0<r:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) d))
 obtain ⟨hg,hs,hSym,hCon,hLo,hHi,hSub⟩:=centroid_symmetric_core M normal off hBody D hVol
 have hD:=M.dilate_valid (2*r) S (by grind) hs
 have h:=M.mono _ _ hDiff hD hSub
 rw[M.dilate _ _ (by grind) hs] at h
 have hPow:0≤power (2*r) d:=Std.le_of_lt (power_positive _ (by grind) d)
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left hLo hPow
 exact Std.le_trans h hM
end R141CentroidOutline
#print axioms R141CentroidOutline.centroid_symmetric_core
#print axioms R141CentroidOutline.centroid_difference_volume

