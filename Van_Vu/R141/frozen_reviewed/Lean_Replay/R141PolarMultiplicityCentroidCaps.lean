
import R141PolarMultiplicity
namespace R141PolarGeometry
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper R141AffineFrame R141CentroidOutline R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def capNorm {A:Type}{d:Nat}(normal:A→V (K:=K) d)(u:V (K:=K) d):A⊕Unit→V (K:=K) d
 |.inl a=>normal a
 |.inr _=>neg u
def capOff {A:Type}(off:A→K)(h:K):A⊕Unit→K
 |.inl a=>off a
 |.inr _=>h
theorem body_cap_eq {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(u:V (K:=K) d)(h:K):
 Body (capNorm normal u) (capOff off h)=Capped (Body normal off) u h:=by
 funext x;apply propext;constructor
 · intro hx
   refine ⟨fun a=>hx (.inl a),?_⟩
   have h':=hx (.inr ())
   change 0≤height (neg u) h x at h'
   unfold height at h'
   rw[dot_comm,dot_neg,dot_comm x u] at h'
   grind
 · intro hx a
   cases a with
   |inl a=>exact hx.1 a
   |inr a=>
     change 0≤height (neg u) h x
     unfold height;rw[dot_comm,dot_neg,dot_comm x u]
     have h0:=hx.2;grind
noncomputable def capCenter {A:Type}{d:Nat}{M:AffineVolumeModel d K}(normal:A→V (K:=K) d)(off:A→K)(u:V (K:=K) d)(h:K)
 (D:VolumeCentroid M (Body (capNorm normal u) (capOff off h))):V (K:=K) d:=centroid D
def capShape {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(u:V (K:=K) d)(h:K)(g:V (K:=K) d):V (K:=K) d→Prop:=
 Shape (capNorm normal u) (capOff off h) g
theorem cap_centroid_polar_data {A:Type}{d:Nat}(M:AffineVolumeModel d K)(normal:A→V (K:=K) d)(off:A→K)
 (hBody:M.valid (Body normal off))(h0:Body normal off zeroV)(u:V (K:=K) d)(h:K)(hh:0≤h)
 (D:VolumeCentroid M (Body (capNorm normal u) (capOff off h)))
 (hV:0<M.vol (Capped (Body normal off) u h))
 (H:SymmetricData M (capShape normal off u h (centroid D))):
 let g:=centroid D
 let B:=capShape normal off u h g
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 let U:=DilSet (2*r) B
 Capped (Body normal off) u h g∧
 (∀v,B v→Body normal off (add g v)∧Body normal off (sub g v))∧
 M.vol (Capped (Body normal off) u h)≤power r d*M.vol B∧
 (∀x,Capped (Body normal off) u h x→U x)∧
 M.vol U≤power (2*r) d*M.vol (Capped (Body normal off) u h)∧
 Nonempty (SymmetricData M U):=by
 let C:=Body (capNorm normal u) (capOff off h)
 let g:=centroid D
 let B:=capShape normal off u h g
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 let U:=DilSet (2*r) B
 have hEq:C=Capped (Body normal off) u h:=body_cap_eq normal off u h
 have hC:M.valid C:=by rw[hEq];exact M.cap_valid _ hBody u h
 have hVol:0<M.vol C:=by rw[hEq];exact hV
 have hC0:C zeroV:=by
   rw[hEq]
   refine ⟨h0,?_⟩
   unfold dot zeroV
   have e:(fun i=>u i*(0:K))=(fun _=>0):=by funext i;grind
   rw[e,sum_zero];exact hh
 obtain ⟨hg,hBv,hSym,hCvx,hLo,hHi,hDiff⟩:=centroid_symmetric_core M (capNorm normal u) (capOff off h) hC D hVol
 have hCg:C g:=hg
 rw[hEq] at hCg
 have hSection:∀v,B v→Body normal off (add g v)∧Body normal off (sub g v):=by
   intro v hv
   have h:=((shape_actual_symmetry (capNorm normal u) (capOff off h) g v).mp hv)
   change C (add g v)∧C (sub g v) at h
   rw[hEq] at h
   exact ⟨h.1.1,h.2.1⟩
 have hOuter:=centroid_outer_symmetry M (capNorm normal u) (capOff off h) hC D hVol hC0
 change (∀x,C x→U x)∧M.vol U≤power (2*r) d*M.vol C at hOuter
 rw[hEq] at hOuter
 have hVolB:M.vol (Capped (Body normal off) u h)≤power r d*M.vol B:=by rw[←hEq];exact hHi
 have hr:0<r:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) d))
 exact ⟨hCg,hSection,hVolB,hOuter.1,hOuter.2,⟨symmetric_data_dilate M B H (2*r) (by grind)⟩⟩
end R141PolarGeometry
#print axioms R141PolarGeometry.body_cap_eq
#print axioms R141PolarGeometry.cap_centroid_polar_data

namespace R141PolarGeometry
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper R141AffineFrame R141CentroidOutline R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem polar_multiplicity_centroid_caps (sup:SupExists (K:=K)){A:Type}{d m:Nat}(M:AffineVolumeModel (d+1) K)(L:LinearVolume M)
 (P:Volume (V (K:=K) (d+1)) K)(V0:VolumeAgreement M P)
 (normal:A→V (K:=K) (d+1))(off:A→K)
 (hS:M.valid (Body normal off))(h0:Body normal off zeroV)
 (sym:SymmetricData M (SymRegion (Body normal off)))(hWpos:0<M.vol (SymRegion (Body normal off)))
 (hP:M.valid (PBody (Body normal off)))(hPpos:0<M.vol (PBody (Body normal off)))
 (cent:VolumeCentroid M (Body (fun y:{y // Body normal off y}=>y.val) (fun _=>2)))
 (u:Fin m→V (K:=K) (d+1))(a:Fin m→K)(part:Fin m→V (K:=K) (d+1)→Prop)
 (ha:∀i,a i≤1)(hpart:∀i y,part i y→Capped (Body normal off) (u i) (a i) y)
 (hdis:∀i j y,i≠j→part i y→¬part j y)
 (hPart:∀i,M.valid (part i))(hE:∀i,M.valid (EBody (Body normal off) (u i)))
 (hu:∀i y,Body normal off y→-1≤dot (u i) y)
 (cent1:∀i,VolumeCentroid M (Body (capNorm normal (u i)) (capOff off 1)))
 (cent3:∀i,VolumeCentroid M (Body (capNorm normal (u i)) (capOff off 3)))
 (data1:∀i,SymmetricData M (capShape normal off (u i) 1 (centroid (cent1 i))))
 (data3:∀i,SymmetricData M (capShape normal off (u i) 3 (centroid (cent3 i))))
 (s lo hi:K)(hs:0<s)(hlo:0<lo)(hhi:0<hi)
 (hPartVol:∀i,lo*s≤M.vol (part i))(hStarVol:∀i,M.vol (Star (Body normal off) (u i))≤hi*s)
 (hWet:M.valid (Wet M (PBody (Body normal off))
  ((capConstant (d+1))*((lo*(power (2*(power (2:K)⁻¹ (d+1))⁻¹) (d+1))⁻¹)*s)⁻¹))):
 let r:=2*(power (2:K)⁻¹ (d+1))⁻¹
 let b0:=lo*(power r (d+1))⁻¹
 let u0:=power (2*r) (d+1)*hi
 power (m:K) (d+1)*power (eConstant (d+1)) (d+1)*b0*power (M.vol (SymRegion (Body normal off))) d
 ≤ power ((hi*lo⁻¹)*u0) (d+1)*wetConstant (d+1)*capConstant (d+1)*power (pConstant (d+1)) d*power s d:=by
 let S:=Body normal off
 let r:=2*(power (2:K)⁻¹ (d+1))⁻¹
 let b0:=lo*(power r (d+1))⁻¹
 let u0:=power (2*r) (d+1)*hi
 let b:=fun i=>centroid (cent1 i)
 let B:=fun i=>capShape normal off (u i) 1 (b i)
 let U:=fun i=>DilSet (2*r) (capShape normal off (u i) 3 (centroid (cent3 i)))
 have hr:0<r:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _))
 have hb0:0<b0:=OrderedRing.mul_pos hlo (Field.IsOrdered.inv_pos_iff.mpr (power_positive r hr _))
 have hu0:0<u0:=OrderedRing.mul_pos (power_positive _ (by grind) _) hhi
 have hL:0<lo*s:=OrderedRing.mul_pos hlo hs
 have h1V:∀i,lo*s≤M.vol (Capped S (u i) 1):=by
   intro i
   apply Std.le_trans (hPartVol i)
   apply M.mono _ _ (hPart i) (M.cap_valid _ hS _ _)
   intro y hy
   have h:=hpart i y hy
   exact ⟨h.1,by have h' :=h.2;have h'' :=ha i;grind⟩
 have h3V:∀i,lo*s≤M.vol (Capped S (u i) 3):=by
   intro i
   apply Std.le_trans (h1V i)
   apply M.mono _ _ (M.cap_valid _ hS _ _) (M.cap_valid _ hS _ _)
   intro y hy
   exact ⟨hy.1,by have h:=hy.2;grind⟩
 have hD1:∀i,Capped S (u i) 1 (b i)∧
    (∀v,B i v→S (add (b i) v)∧S (sub (b i) v))∧
    M.vol (Capped S (u i) 1)≤power r (d+1)*M.vol (B i):=by
   intro i
   have hPos:0<M.vol (Capped S (u i) 1):=by have h:=h1V i;grind
   have h:=cap_centroid_polar_data M normal off hS h0 (u i) 1 (by grind) (cent1 i) hPos (data1 i)
   exact ⟨h.1,h.2.1,h.2.2.1⟩
 have hD3:∀i,(∀x,Star S (u i) x→U i x)∧M.vol (U i)≤power (2*r) (d+1)*M.vol (Star S (u i)):=by
   intro i
   have hPos:0<M.vol (Capped S (u i) 3):=by have h:=h3V i;grind
   have h:=cap_centroid_polar_data M normal off hS h0 (u i) 3 (by grind) (cent3 i) hPos (data3 i)
   exact ⟨h.2.2.2.1,h.2.2.2.2.1⟩
 have hUdata:∀i,SymmetricData M (U i):=fun i=>symmetric_data_dilate M _ (data3 i) (2*r) (by grind)
 have hBvol:∀i,b0*s≤M.vol (B i):=by
   intro i
   have hp:0<power r (d+1):=power_positive r hr _
   have hi:0<(power r (d+1))⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hp
   have h:=Std.le_trans (h1V i) (hD1 i).2.2
   have hm:=OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤(power r (d+1))⁻¹ by grind)
   have hne:power r (d+1)≠0:=by grind
   have he:power r (d+1)*M.vol (B i)*(power r (d+1))⁻¹=M.vol (B i):=by grind
   rw[he] at hm
   unfold b0;grind
 have hUvol:∀i,M.vol (U i)≤u0*s:=by
   intro i
   have hp:0≤power (2*r) (d+1):=Std.le_of_lt (power_positive _ (by grind) _)
   have h:=OrderedRing.mul_le_mul_of_nonneg_left (hStarVol i) hp
   unfold u0
   have hh:=Std.le_trans (hD3 i).2 h
   grind
 exact polar_multiplicity_power sup M L P V0 S (body_convex normal off) h0 sym hWpos hP hPpos cent
   u b a part B U ha hpart hdis hPart (fun i=>M.cap_valid _ hS _ _) hE hu
   (fun i=>(hD1 i).1) (fun i=>(hD1 i).2.1) data1 hUdata (fun i=>(hD3 i).1)
   s lo hi b0 u0 hs hlo hhi hb0 hu0 hPartVol hStarVol hBvol hUvol hWet
end R141PolarGeometry
#print axioms R141PolarGeometry.polar_multiplicity_centroid_caps

