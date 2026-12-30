import R141ActiveCapNormalization
import R141LocalPolarMultiplicity
namespace R141ActivePolarBound
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141CapWidth R141LocalPolarMultiplicity R141ActiveCapNormalization R141PositiveRoots
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
structure PolarBodyData {A:Type}{d:Nat}(M:AffineVolumeModel d K)(normal:A→V (K:=K) d)(off:A→K) where
 P:Volume (V (K:=K) d) K
 agree:LocalPolarVolumeAgreement M P (Body normal off)
 sym:SymmetricData M (SymRegion (Body normal off))
 sym_pos:0<M.vol (SymRegion (Body normal off))
 polar_valid:M.valid (PBody (Body normal off))
 polar_pos:0<M.vol (PBody (Body normal off))
 polar_centroid:VolumeCentroid M (Body (fun y:{y // Body normal off y}=>y.val) (fun _=>2))
 E_valid:∀u,M.valid (EBody (Body normal off) u)
 cap_centroid:∀u a,0<M.vol (Capped (Body normal off) u a)→Nonempty (VolumeCentroid M (Body (capNorm normal u) (capOff off a)))
 cap_sym:∀u a (C:VolumeCentroid M (Body (capNorm normal u) (capOff off a))),0<M.vol (Capped (Body normal off) u a)→Nonempty (SymmetricData M (capShape normal off u a (centroid C)))
 wet_valid:∀t,0<t→M.valid (Wet M (PBody (Body normal off)) t)
noncomputable def polarMultiplicityConstant (d:Nat)(lo hi:K):K:=
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 let b0:=lo*(power r d)⁻¹
 let h:=power (4:K) d*hi
 let u0:=power (2*r) d*h
 power ((h*lo⁻¹)*u0) d*wetConstant d*capConstant d*power (pConstant d) (d-1)*(power (eConstant d) d*b0)⁻¹
theorem polar_ratio_conversion (d:Nat)(m w s lo hi:K)(_hs:0<s)(hw:0<w)(hlo:0<lo)(_hhi:0<hi)
 (H:let r:=2*(power (2:K)⁻¹ (d+1))⁻¹
    let h:=power (4:K) (d+1)*hi
    let b0:=lo*(power r (d+1))⁻¹
    let u0:=power (2*r) (d+1)*h
    power m (d+1)*power (eConstant (d+1)) (d+1)*b0*power w d≤
    power ((h*lo⁻¹)*u0) (d+1)*wetConstant (d+1)*capConstant (d+1)*power (pConstant (d+1)) d*power s d):
 power m (d+1)≤polarMultiplicityConstant (d+1) lo hi*power (s*w⁻¹) d:=by
 let n:=d+1
 let r:=2*(power (2:K)⁻¹ n)⁻¹
 let h:=power (4:K) n*hi
 let b0:=lo*(power r n)⁻¹
 let u0:=power (2*r) n*h
 let e:=power (eConstant n) n*b0
 let T:=power ((h*lo⁻¹)*u0) n*wetConstant n*capConstant n*power (pConstant n) d
 have hr:0<r:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ (by grind) _))
 have hb0:0<b0:=OrderedRing.mul_pos hlo (Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ hr _))
 have he:0<e:=OrderedRing.mul_pos (R141PoissonAnalytic.power_positive _ (constants_positive (K:=K) n).2.1 _) hb0
 have hwP:0<power w d:=R141PoissonAnalytic.power_positive _ hw _
 have eW:0<e*power w d:=OrderedRing.mul_pos he hwP
 have hI:0<(e*power w d)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr eW
 have H':power m n*e*power w d≤T*power s d:=by
   change power m n*power (eConstant n) n*b0*power w d≤T*power s d at H
   unfold e;grind
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right H' (Std.le_of_lt hI)
 have hE:power m n*e*power w d*(e*power w d)⁻¹=power m n:=by
   have h:=Field.mul_inv_cancel (show e*power w d≠0 by grind)
   grind
 rw[hE,Field.inv_mul] at hM
 unfold polarMultiplicityConstant
 rw[power_product,R141PositiveRoots.power_inverse w (by grind)]
 change power m n≤T*e⁻¹*(power s d*(power w d)⁻¹)
 grind
theorem actual_active_polar_bound (sup:SupExists (K:=K)){A:Type}{d m:Nat}(M:AffineVolumeModel (d+1) K)(L:LinearVolume M)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hS:M.valid (Body normal off))(h0:Body normal off zeroV)
 (data:PolarBodyData M normal off)
 (u p:Fin m→V (K:=K) (d+1))(a:Fin m→K)(part:Fin m→V (K:=K) (d+1)→Prop)
 (hu:∀i,∃j,u i j≠0)(ha:∀i,0≤a i)
 (hp:∀i,Body normal off (p i))(hMin:∀i x,Body normal off x→dot (u i) (p i)≤dot (u i) x)
 (hPart:∀i,M.valid (part i))(hSub:∀i x,part i x→Capped (Body normal off) (u i) (a i) x)
 (hDis:∀i j x,i≠j→part i x→¬part j x)
 (s lo hi:K)(hs:0<s)(hlo:0<lo)(hhi:0<hi)
 (hPvol:∀i,lo*s≤M.vol (part i))(hCvol:∀i,M.vol (Capped (Body normal off) (u i) (a i))≤hi*s):
 power (m:K) (d+1)≤polarMultiplicityConstant (d+1) lo hi*power (s*(M.vol (SymRegion (Body normal off)))⁻¹) d:=by
 let S:=Body normal off
 let H:=fun i=>a i-dot (u i) (p i)
 let v:=fun i=>scale (H i)⁻¹ (u i)
 let b:=fun i=>a i*(H i)⁻¹
 let h:=power (4:K) (d+1)*hi
 have hHi:0<hi*s:=OrderedRing.mul_pos hhi hs
 have hH:∀i,0<H i:=by
   intro i
   have hneg:=support_negative_from_symmetric_box S (u i) (p i) (hu i) data.sym.delta data.sym.delta_pos data.sym.box (hMin i)
   unfold H
   have hh:=ha i
   grind
 have hNorm:=fun i=>normalize_cap_geometry M S hS (body_convex normal off) (u i) (p i) (hp i) (hMin i) (a i) (ha i)
    (support_negative_from_symmetric_box S (u i) (p i) (hu i) data.sym.delta data.sym.delta_pos data.sym.box (hMin i))
    (hi*s) hHi (hCvol i)
 have hb:∀i,b i≤1:=fun i=>(hNorm i).2.1
 have hv:∀i x,S x→ -1≤dot (v i) x:=fun i=>(hNorm i).2.2.1
 have heq:∀i,Capped S (v i) (b i)=Capped S (u i) (a i):=fun i=>(hNorm i).2.2.2.1
 have hStar:∀i,M.vol (Star S (v i))≤h*s:=by
   intro i
   have hh: M.vol (Star S (v i))≤power (4:K) (d+1)*(hi*s):=(hNorm i).2.2.2.2
   unfold h
   grind
 have hSub':∀i x,part i x→Capped S (v i) (b i) x:=by intro i x hx;rw[heq i];exact hSub i x hx
 have h1:∀i,0<M.vol (Capped S (v i) 1):=by
   intro i
   have hV:=M.mono _ _ (hPart i) (M.cap_valid _ hS _ _) (fun x hx=>⟨(hSub' i x hx).1,Std.le_trans (hSub' i x hx).2 (hb i)⟩)
   exact Std.lt_of_lt_of_le (OrderedRing.mul_pos hlo hs) (Std.le_trans (hPvol i) hV)
 have h3:∀i,0<M.vol (Capped S (v i) 3):=by
   intro i
   have hV:=M.mono (Capped S (v i) 1) (Capped S (v i) 3) (M.cap_valid _ hS _ _) (M.cap_valid _ hS _ _) (fun x hx=>⟨hx.1,Std.le_trans hx.2 (show (1:K)≤3 by grind)⟩)
   exact Std.lt_of_lt_of_le (h1 i) hV
 let cent1:=fun i=>Classical.choice (data.cap_centroid (v i) 1 (h1 i))
 let cent3:=fun i=>Classical.choice (data.cap_centroid (v i) 3 (h3 i))
 let data1:=fun i=>Classical.choice (data.cap_sym (v i) 1 (cent1 i) (h1 i))
 let data3:=fun i=>Classical.choice (data.cap_sym (v i) 3 (cent3 i) (h3 i))
 have hh:0<h:=OrderedRing.mul_pos (R141PoissonAnalytic.power_positive _ (by grind) _) hhi
 let r:=2*(power (2:K)⁻¹ (d+1))⁻¹
 have hr:0<r:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ (by grind) _))
 have ht:0<capConstant (d+1)*((lo*(power r (d+1))⁻¹)*s)⁻¹:=OrderedRing.mul_pos (constants_positive (K:=K) (d+1)).2.2.2
   (Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos (OrderedRing.mul_pos hlo (Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ hr _))) hs))
 have X:=polar_multiplicity_centroid_caps_local sup M L data.P normal off data.agree hS h0 data.sym data.sym_pos data.polar_valid data.polar_pos data.polar_centroid
   v b part hb hSub' hDis hPart (fun i=>data.E_valid (v i)) hv cent1 cent3 data1 data3 s lo h hs hlo hh hPvol hStar (data.wet_valid _ ht)
 exact polar_ratio_conversion d (m:K) (M.vol (SymRegion S)) s lo hi hs data.sym_pos hlo hhi X
end R141ActivePolarBound
#print axioms R141ActivePolarBound.actual_active_polar_bound

