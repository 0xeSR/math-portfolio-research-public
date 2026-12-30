
import R141UniformWetUpper
import R141PolarVolumeProduct
import R141MarkedEmptyEvents
namespace R141PolarGeometry
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper R141AffineFrame R141CentroidOutline SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def polarLow (d:Nat):K:=power (2*power (2:K)⁻¹ d) d*power (2*(((d+1:Nat):K)*coeffBound d)⁻¹) d
def polarHigh (d:Nat):K:=power (2*coeffBound d) d*power (2:K) d
theorem polar_low_positive (d:Nat):0<(polarLow d:K):=by
 unfold polarLow
 have h1:0<power (2:K)⁻¹ d:=power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) d
 have h2:0<((d+1:Nat):K)*coeffBound d:=OrderedRing.mul_pos (by grind) (coeff_positive d)
 have h3:0<(((d+1:Nat):K)*coeffBound d)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr h2
 exact OrderedRing.mul_pos (power_positive _ (by grind) d) (power_positive _ (by grind) d)
theorem polar_high_positive (d:Nat):0<(polarHigh d:K):=by
 unfold polarHigh
 have h:=coeff_positive (K:=K) d
 exact OrderedRing.mul_pos (power_positive _ (by grind) d) (power_positive _ (by grind) d)
theorem polar_dilate {d:Nat}(S:V (K:=K) d→Prop)(r:K)(hr:0<r):
 PolarRadius S r=DilSet r (PolarRadius S 1):=by
 funext p;apply propext;constructor
 · intro hp
   let q:=scale r⁻¹ p
   have hri:0<r⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hr
   have hrne:r≠0:=by grind
   have hq:PolarRadius S 1 q:=by
     intro x hx
     have h:=hp x hx
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left h.1 (show 0≤r⁻¹ by grind)
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left h.2 (show 0≤r⁻¹ by grind)
     unfold q;rw[dot_comm,dot_scale,dot_comm x p];grind
   refine ⟨q,hq,?_⟩
   funext i;unfold q scale;grind
 · rintro ⟨q,hq,rfl⟩
   intro x hx
   rw[dot_comm,dot_scale,dot_comm x q]
   have h:=hq x hx
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left h.1 (show 0≤r by grind)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h.2 (show 0≤r by grind)
   grind
structure SymmetricData {d:Nat}(M:AffineVolumeModel d K)(S:V (K:=K) d→Prop) where
 valid:M.valid S
 polar_valid:M.valid (PolarRadius S 1)
 convex:Convex S
 symmetric:Symmetric S
 delta:K
 delta_pos:0<delta
 box:ContainsBox delta S
 maxima:MaxLinear S
theorem polar_radius_product {d:Nat}(M:AffineVolumeModel d K)(L:LinearVolume M)(S:V (K:=K) d→Prop)
 (D:SymmetricData M S)(r:K)(hr:0<r):
 M.valid (PolarRadius S r)∧
 power r d*polarLow d≤M.vol S*M.vol (PolarRadius S r)∧M.vol S*M.vol (PolarRadius S r)≤power r d*polarHigh d:=by
 have h:=polar_product_bounds M L S D.valid D.polar_valid D.convex D.symmetric D.delta D.delta_pos D.box D.maxima
 change polarLow d≤M.vol S*M.vol (PolarRadius S 1)∧M.vol S*M.vol (PolarRadius S 1)≤polarHigh d at h
 rw[polar_dilate S r hr]
 have hV:=M.dilate_valid r _ (by grind) D.polar_valid
 refine ⟨hV,?_⟩
 rw[M.dilate r _ (by grind) D.polar_valid]
 have hp:0≤power r d:=Std.le_of_lt (power_positive r hr d)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left h.1 hp
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h.2 hp
 exact ⟨by grind,by grind⟩
theorem polar_upper_from_volume {d:Nat}(M:AffineVolumeModel d K)(L:LinearVolume M)(S:V (K:=K) d→Prop)
 (D:SymmetricData M S)(r b:K)(hr:0<r)(_hb:0<b)(hLo:b≤M.vol S):
 M.valid (PolarRadius S r)∧b*M.vol (PolarRadius S r)≤power r d*polarHigh d:=by
 obtain ⟨hV,_,hh⟩:=polar_radius_product M L S D r hr
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right hLo (M.nonneg _ hV)
 exact ⟨hV,Std.le_trans hM hh⟩
theorem polar_lower_from_volume {d:Nat}(M:AffineVolumeModel d K)(L:LinearVolume M)(S:V (K:=K) d→Prop)
 (D:SymmetricData M S)(r b:K)(hr:0<r)(_hb:0<b)(hHi:M.vol S≤b):
 M.valid (PolarRadius S r)∧power r d*polarLow d≤b*M.vol (PolarRadius S r):=by
 obtain ⟨hV,hh,_⟩:=polar_radius_product M L S D r hr
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right hHi (M.nonneg _ hV)
 exact ⟨hV,Std.le_trans hh hM⟩
theorem PBody_volume_bound {d:Nat}(M:AffineVolumeModel d K)(L:LinearVolume M)(S:V (K:=K) d→Prop)
 (D:SymmetricData M (SymRegion S))(hP:M.valid (PBody S)):
 M.vol (SymRegion S)*M.vol (PBody S)≤power (2:K) d*polarHigh d:=by
 obtain ⟨hV,_,hP'⟩:=polar_radius_product M L _ D 2 (by grind)
 have hsub:=M.mono _ _ hP hV (fun p hp=>P_in_sym_polar S p hp)
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left hsub (M.nonneg _ D.valid)
 exact Std.le_trans hM hP'
theorem EBody_volume_lower {d:Nat}(M:AffineVolumeModel d K)(L:LinearVolume M)(S U:V (K:=K) d→Prop)
 (u:V (K:=K) d)(D:SymmetricData M U)(hSub:∀x,Star S u x→U x)(hE:M.valid (EBody S u))(b:K)(hb:0<b)(hU:M.vol U≤b):
 power (4:K)⁻¹ d*polarLow d≤b*M.vol (EBody S u):=by
 let r:K:=(4:K)⁻¹
 have hr:0<r:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 obtain ⟨hPV,hP⟩:=polar_lower_from_volume M L U D r b hr hb hU
 have hT:=M.trans_valid u _ hPV
 have hSub':∀p,TransSet u (PolarRadius U r) p→EBody S u p:=by
   intro p hp
   obtain ⟨q,hq,rfl⟩:=hp
   intro y hy
   have h:=hq y (hSub y hy)
   have e:sub (add u q) u=q:=by funext i;unfold sub add;grind
   rw[e]
   unfold r at h
   grind
 have hM:=M.mono _ _ hT hE hSub'
 rw[M.trans u _ hPV] at hM
 exact Std.le_trans hP (OrderedRing.mul_le_mul_of_nonneg_left hM (by grind))
def DualCap {d:Nat}(S:V (K:=K) d→Prop)(b:V (K:=K) d):V (K:=K) d→Prop:=Capped (PBody S) b 2
theorem dual_cap_volume_bound {d:Nat}(M:AffineVolumeModel d K)(L:LinearVolume M)(S B:V (K:=K) d→Prop)
 (b:V (K:=K) d)(D:SymmetricData M B)(hP:M.valid (PBody S))
 (hSection:∀v,B v→S (add b v)∧S (sub b v))(c:K)(hc:0<c)(hB:c≤M.vol B):
 c*M.vol (DualCap S b)≤power (4:K) d*polarHigh d:=by
 have hCap:M.valid (DualCap S b):=M.cap_valid _ hP _ _
 obtain ⟨hV,hP'⟩:=polar_upper_from_volume M L B D 4 c (by grind) hc hB
 have hSub:∀p,DualCap S b p→PolarRadius B 4 p:=by
   intro p hp
   have e:dot p b≤2:=by rw[dot_comm];exact hp.2
   exact polar_cap_in_section_polar S B b p hp.1 e hSection
 have hM:=M.mono _ _ hCap hV hSub
 have hM':=OrderedRing.mul_le_mul_of_nonneg_left hM (show 0≤c by grind)
 exact Std.le_trans hM' hP'
end R141PolarGeometry
#print axioms R141PolarGeometry.polar_radius_product
#print axioms R141PolarGeometry.PBody_volume_bound
#print axioms R141PolarGeometry.EBody_volume_lower
#print axioms R141PolarGeometry.dual_cap_volume_bound

namespace R141PolarGeometry
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper R141AffineFrame R141CentroidOutline R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem polar_dilated_body {d:Nat}(S:V (K:=K) d→Prop)(a:K)(ha:0<a):
 PolarRadius (DilSet a S) 1=PolarRadius S a⁻¹:=by
 funext p;apply propext;constructor
 · intro hp x hx
   have h:=hp (scale a x) ⟨x,hx,rfl⟩
   rw[dot_scale] at h
   have hi:0<a⁻¹:=Field.IsOrdered.inv_pos_iff.mpr ha
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left h.1 (show 0≤a⁻¹ by grind)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h.2 (show 0≤a⁻¹ by grind)
   have hne:a≠0:=by grind
   have e:a⁻¹*(a*dot p x)=dot p x:=by grind
   rw[e] at h1 h2
   exact ⟨by grind,by grind⟩
 · intro hp x hx
   obtain ⟨y,hy,rfl⟩:=hx
   have h:=hp y hy
   rw[dot_scale]
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left h.1 (show 0≤a by grind)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h.2 (show 0≤a by grind)
   have hne:a≠0:=by grind
   grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dilate_convex_general {d:Nat}(S:V (K:=K) d→Prop)(hC:Convex S)(a:K):Convex (DilSet a S):=by
 intro x y t ht ht1 hx hy
 obtain ⟨u,hu,rfl⟩:=hx
 obtain ⟨v,hv,rfl⟩:=hy
 refine ⟨mix t u v,hC u v t ht ht1 hu hv,?_⟩
 funext i;unfold mix scale;grind
noncomputable def symmetric_data_dilate {d:Nat}(M:AffineVolumeModel d K)(S:V (K:=K) d→Prop)(D:SymmetricData M S)(a:K)(ha:0<a):
 SymmetricData M (DilSet a S):=by
 have hV:M.valid (DilSet a S):=M.dilate_valid a S (by grind) D.valid
 have hi:0<a⁻¹:=Field.IsOrdered.inv_pos_iff.mpr ha
 have hpV:M.valid (PolarRadius (DilSet a S) 1):=by
   rw[polar_dilated_body S a ha,polar_dilate S a⁻¹ hi]
   exact M.dilate_valid _ _ (by grind) D.polar_valid
 have hlin:Linear (scale a:V (K:=K) d→V (K:=K) d):=by
   constructor
   · intro x y;funext i;unfold add scale;grind
   · intro c x;funext i;unfold scale;grind
 have hEq:DilSet a S=Image (scale a) S:=by
   funext x;apply propext;constructor
   · rintro ⟨y,hy,he⟩;exact ⟨y,hy,he.symm⟩
   · rintro ⟨y,hy,he⟩;exact ⟨y,hy,he.symm⟩
 have hMax:MaxLinear (DilSet a S):=by rw[hEq];exact linear_image_max (scale a) hlin S D.maxima
 have hd:0<a*D.delta:=OrderedRing.mul_pos ha D.delta_pos
 refine ⟨hV,hpV,dilate_convex_general S D.convex a,dilate_symmetric S a D.symmetric,a*D.delta,hd,?_,hMax⟩
 intro x hx
 let y:=scale a⁻¹ x
 have hY:S y:=by
   apply D.box
   intro i
   have hiB:Bound a⁻¹ a⁻¹:=by unfold Bound;grind
   have h:=bounded_mul _ _ _ _ hiB (hx i)
   have hne:a≠0:=by grind
   have e:a⁻¹*(a*D.delta)=D.delta:=by grind
   rw[e] at h
   exact h
 refine ⟨y,hY,?_⟩
 funext i;unfold y scale
 have hne:a≠0:=by grind
 grind
theorem centroid_outer_symmetry {A:Type}{d:Nat}(M:AffineVolumeModel d K)(normal:A→V (K:=K) d)(off:A→K)
 (hBody:M.valid (Body normal off))(D:VolumeCentroid M (Body normal off))(hVol:0<M.vol (Body normal off))
 (h0:Body normal off zeroV):
 let g:=centroid D
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 let S:=Shape normal off g
 let U:=DilSet (2*r) S
 (∀x,Body normal off x→U x)∧M.vol U≤power (2*r) d*M.vol (Body normal off):=by
 let g:=centroid D
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 let S:=Shape normal off g
 let U:=DilSet (2*r) S
 have hr:0<r:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) d))
 obtain ⟨hg,hSv,hSym,hSC,hLo,hHi,hDiff⟩:=centroid_symmetric_core M normal off hBody D hVol
 have hSub:∀x,Body normal off x→U x:=by
   intro x hx
   have h:=hDiff (sub x zeroV) ⟨x,zeroV,hx,h0,rfl⟩
   have e:sub x zeroV=x:=by funext i;unfold sub zeroV;grind
   rwa[e] at h
 have hV:M.vol U=power (2*r) d*M.vol S:=by unfold U;exact M.dilate _ _ (by grind) hSv
 refine ⟨hSub,?_⟩
 rw[hV]
 exact OrderedRing.mul_le_mul_of_nonneg_left hLo (Std.le_of_lt (power_positive _ (by grind) d))
end R141PolarGeometry
#print axioms R141PolarGeometry.polar_dilated_body
#print axioms R141PolarGeometry.symmetric_data_dilate
#print axioms R141PolarGeometry.centroid_outer_symmetry

namespace R141PolarGeometry
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper R141AffineFrame R141CentroidOutline SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
structure VolumeAgreement {d:Nat}(M:AffineVolumeModel d K)(P:Volume (V (K:=K) d) K) where
 valid:∀A,M.valid A→P.valid (indicator A)
 equal:∀A,M.valid A→vol P A=M.vol A
theorem pbody_as_body {d:Nat}(S:V (K:=K) d→Prop):
 PBody S=Body (fun y:{y // S y}=>y.val) (fun _=>2):=by
 funext p;apply propext;constructor
 · intro hp y
   have h:=hp y.val y.property
   unfold height;rw[dot_comm];grind
 · intro hp y hy
   have h:=hp ⟨y,hy⟩
   unfold height at h;rw[dot_comm] at h;grind

-- Exact numerical conversion to the dimension-power form of multiplicity.
theorem multiplicity_power_algebra (d:Nat)(m e o u s W b k c P w p:K)
 (hm:0≤m)(he:0<e)(ho:0≤o)(hu:0<u)(hs:0<s)(_hW:0≤W)(hb:0<b)(hk:0<k)(hc:0<c)(hP:0≤P)(hw:0<w)(_hp:0<p)
 (h1:m*e≤o*u*s*W)(h2:power W (d+1)*b*s≤k*c*power P d)(h3:w*P≤p):
 power m (d+1)*power e (d+1)*b*power w d≤power (o*u) (d+1)*k*c*power p d*power s d:=by
 have hmE:=OrderedRing.mul_nonneg hm (by grind : 0≤e)
 have hA:=power_monotone (m*e) (o*u*s*W) hmE h1 (d+1)
 rw[power_product,power_product,power_product] at hA
 have hO:0≤power (o*u) (d+1):=R141MarkedEmptiness.power_nonneg _ (OrderedRing.mul_nonneg ho (by grind)) _
 have hS:0≤power s (d+1):=Std.le_of_lt (power_positive s hs _)
 have hPw:0≤power w d:=Std.le_of_lt (power_positive w hw _)
 have hPP:0≤power P d:=R141MarkedEmptiness.power_nonneg _ hP _
 have hBS:0≤b*s:=OrderedRing.mul_nonneg (by grind) (by grind)
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_right hA (OrderedRing.mul_nonneg hBS hPw)
 have hMul2:=OrderedRing.mul_le_mul_of_nonneg_left h2 (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hO hS) hPw)
 have heL:(power m (d+1)*power e (d+1))*(b*s*power w d)=(power m (d+1)*power e (d+1)*b*power w d)*s:=by grind
 have heR:(power (o*u) (d+1)*power s (d+1)*power W (d+1))*(b*s*power w d)=
   (power (o*u) (d+1)*power s (d+1)*power w d)*(power W (d+1)*b*s):=by grind
 rw[heL,heR] at hMul
 have hM:=Std.le_trans hMul hMul2
 have hWP:=OrderedRing.mul_nonneg (show 0≤w by grind) hP
 have hPow:=power_monotone (w*P) p hWP h3 d
 rw[power_product] at hPow
 have hCoeff:0≤power (o*u) (d+1)*power s (d+1)*k*c:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hO hS) (by grind)) (by grind)
 have hM2:=OrderedRing.mul_le_mul_of_nonneg_left hPow hCoeff
 have hER:(power (o*u) (d+1)*power s (d+1)*power w d)*(k*c*power P d)=
   (power (o*u) (d+1)*power s (d+1)*k*c)*(power w d*power P d):=by grind
 rw[hER] at hM
 have hM3:=Std.le_trans hM hM2
 have hES:(power (o*u) (d+1)*power s (d+1)*k*c)*power p d=
    (power (o*u) (d+1)*k*c*power p d*power s d)*s:=by simp only[power];grind
 rw[hES] at hM3
 by_cases h:power m (d+1)*power e (d+1)*b*power w d≤power (o*u) (d+1)*k*c*power p d*power s d
 · exact h
 · have h':power (o*u) (d+1)*k*c*power p d*power s d<power m (d+1)*power e (d+1)*b*power w d:=by grind
   have hM4:=OrderedRing.mul_lt_mul_of_pos_right h' hs
   grind
end R141PolarGeometry
#print axioms R141PolarGeometry.multiplicity_power_algebra

namespace R141PolarGeometry
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper R141AffineFrame R141CentroidOutline SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def wetConstant (d:Nat):K:=4*(1+power (d:K) d)*power (2*(power (2:K)⁻¹ d)⁻¹) d
def eConstant (d:Nat):K:=power (4:K)⁻¹ d*polarLow d
def pConstant (d:Nat):K:=power (2:K) d*polarHigh d
def capConstant (d:Nat):K:=power (4:K) d*polarHigh d
theorem constants_positive (d:Nat):
 0<(wetConstant d:K)∧0<(eConstant d:K)∧0<(pConstant d:K)∧0<(capConstant d:K):=by
 have hR:0<2*(power (2:K)⁻¹ d)⁻¹:=OrderedRing.mul_pos (by grind)
   (Field.IsOrdered.inv_pos_iff.mpr (power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) d))
 have hd:R141MarkedEmptiness.power_nonneg (K:=K) (d:K) (R141AdmissibleCoupling.nat_nonneg _) d = R141MarkedEmptiness.power_nonneg (K:=K) (d:K) (R141AdmissibleCoupling.nat_nonneg _) d:=rfl
 have hD:0≤power (d:K) d:=R141MarkedEmptiness.power_nonneg _ (R141AdmissibleCoupling.nat_nonneg _) _
 have hw:0<(wetConstant d:K):=by unfold wetConstant;exact OrderedRing.mul_pos (by grind) (power_positive _ hR d)
 have he:0<(eConstant d:K):=OrderedRing.mul_pos (power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) d) (polar_low_positive d)
 have hp:0<(pConstant d:K):=OrderedRing.mul_pos (power_positive _ (by grind) d) (polar_high_positive d)
 have hc:0<(capConstant d:K):=OrderedRing.mul_pos (power_positive _ (by grind) d) (polar_high_positive d)
 exact ⟨hw,he,hp,hc⟩

theorem polar_multiplicity_power (sup:SupExists (K:=K)){d m:Nat}(M:AffineVolumeModel (d+1) K)(L:LinearVolume M)
 (P:Volume (V (K:=K) (d+1)) K)(A:VolumeAgreement M P)
 (S:V (K:=K) (d+1)→Prop)(hS:Convex S)(h0:S zeroV)
 (sym:SymmetricData M (SymRegion S))(hWpos:0<M.vol (SymRegion S))
 (hP:M.valid (PBody S))(hPpos:0<M.vol (PBody S))
 (cent:VolumeCentroid M (Body (fun y:{y // S y}=>y.val) (fun _=>2)))
 (u b:Fin m→V (K:=K) (d+1))(a:Fin m→K)(part B U:Fin m→V (K:=K) (d+1)→Prop)
 (ha:∀i,a i≤1)(hpart:∀i y,part i y→Capped S (u i) (a i) y)
 (hdis:∀i j y,i≠j→part i y→¬part j y)
 (hPart:∀i,M.valid (part i))(hStar:∀i,M.valid (Star S (u i)))
 (hE:∀i,M.valid (EBody S (u i)))
 (hu:∀i y,S y→-1≤dot (u i) y)(hb:∀i,Capped S (u i) 1 (b i))
 (hSection:∀i v,B i v→S (add (b i) v)∧S (sub (b i) v))
 (hBdata:∀i,SymmetricData M (B i))(hUdata:∀i,SymmetricData M (U i))
 (hUsub:∀i y,Star S (u i) y→U i y)
 (s lo hi b0 u0:K)(hs:0<s)(hlo:0<lo)(hhi:0<hi)(hb0:0<b0)(hu0:0<u0)
 (hPartVol:∀i,lo*s≤M.vol (part i))(hStarVol:∀i,M.vol (Star S (u i))≤hi*s)
 (hBvol:∀i,b0*s≤M.vol (B i))(hUvol:∀i,M.vol (U i)≤u0*s)
 (hWet:M.valid (Wet M (PBody S) ((capConstant (d+1))*(b0*s)⁻¹))):
 power (m:K) (d+1)*power (eConstant (d+1)) (d+1)*b0*power (M.vol (SymRegion S)) d
 ≤ power ((hi*lo⁻¹)*u0) (d+1)*wetConstant (d+1)*capConstant (d+1)*power (pConstant (d+1)) d*power s d:=by
 let n:=d+1
 let e:K:=eConstant n
 let c:K:=capConstant n
 let pc:K:=pConstant n
 let k:K:=wetConstant n
 let o:=hi*lo⁻¹
 let t:=c*(b0*s)⁻¹
 let W:=Wet M (PBody S) t
 have hC:=constants_positive (K:=K) n
 have he:0<e:=hC.2.1
 have hc:0<c:=hC.2.2.2
 have hpc:0<pc:=hC.2.2.1
 have hk:0<k:=hC.1
 have hloS:0<lo*s:=OrderedRing.mul_pos hlo hs
 have hbS:0<b0*s:=OrderedRing.mul_pos hb0 hs
 have huS:0<u0*s:=OrderedRing.mul_pos hu0 hs
 have hhiS:0<hi*s:=OrderedRing.mul_pos hhi hs
 have ho:0≤o:=OrderedRing.mul_nonneg (by grind) (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
 have ht:0<t:=OrderedRing.mul_pos hc (Field.IsOrdered.inv_pos_iff.mpr hbS)
 have hEL:∀i,e*(u0*s)⁻¹≤M.vol (EBody S (u i)):=by
   intro i
   have h:=EBody_volume_lower M L S (U i) (u i) (hUdata i) (hUsub i) (hE i) (u0*s) huS (hUvol i)
   change e≤(u0*s)*M.vol (EBody S (u i)) at h
   have hh:=OrderedRing.mul_le_mul_of_nonneg_right h (Field.IsOrdered.inv_nonneg_iff.mpr (by grind : 0≤u0*s))
   have hne:u0*s≠0:=by grind
   have ee:u0*s*M.vol (EBody S (u i))*(u0*s)⁻¹=M.vol (EBody S (u i)):=by grind
   rwa[ee] at hh
 have hCap:∀i,M.vol (DualCap S (b i))≤t:=by
   intro i
   have h:=dual_cap_volume_bound M L S (B i) (b i) (hBdata i) hP (hSection i) (b0*s) hbS (hBvol i)
   change b0*s*M.vol (DualCap S (b i))≤c at h
   have hh:=OrderedRing.mul_le_mul_of_nonneg_right h (Field.IsOrdered.inv_nonneg_iff.mpr (by grind : 0≤b0*s))
   have hne:b0*s≠0:=by grind
   have ee:b0*s*M.vol (DualCap S (b i))*(b0*s)⁻¹=M.vol (DualCap S (b i)):=by grind
   rwa[ee] at hh
 have hSub:∀i p,EBody S (u i) p→W p:=by
   intro i p hp
   have h:=E_in_polar_cap S hS h0 (u i) p (b i) (hu i) (hb i) hp
   refine ⟨b i,2,⟨h.1,?_⟩,hCap i⟩
   rw[dot_comm];exact h.2
 have hOverlap:∀p,countSet (K:=K) (fun i=>EBody S (u i)) p≤o:=by
   intro p
   have hh:=R141PolarMain.polar_overlap_count P S hS h0 u a part ha hpart hdis
      (fun i=>A.valid _ (hPart i)) (fun i=>A.valid _ (hStar i)) (lo*s) (hi*s) hloS (by grind)
      (fun i=>by rw[A.equal _ (hPart i)];exact hPartVol i)
      (fun i=>by rw[A.equal _ (hStar i)];exact hStarVol i) p
   have hne:lo*s≠0:=by grind
   have heq:(hi*s)*(lo*s)⁻¹=o:=by unfold o;grind
   rwa[heq] at hh
 have hCount:=integrated_multiplicity P (fun i=>EBody S (u i)) W
   (fun i=>A.valid _ (hE i)) (A.valid _ hWet) hSub o (e*(u0*s)⁻¹) ho hOverlap
   (fun i=>by rw[A.equal _ (hE i)];exact hEL i)
 rw[A.equal _ hWet] at hCount
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right hCount (show 0≤u0*s by grind)
 have hne:u0*s≠0:=by grind
 have hEq:(m:K)*(e*(u0*s)⁻¹)*(u0*s)=(m:K)*e:=by grind
 rw[hEq] at hM
 have h1:(m:K)*e≤o*u0*s*M.vol W:=by grind
 have hPbound:=PBody_volume_bound M L S sym hP
 change M.vol (SymRegion S)*M.vol (PBody S)≤pc at hPbound
 have hPbody:=pbody_as_body (K:=K) S
 have hWet' :M.valid (Wet M (Body (fun y:{y // S y}=>y.val) (fun _=>2)) t):=by rw[←hPbody];exact hWet
 have hBody:M.valid (Body (fun y:{y // S y}=>y.val) (fun _=>2)):=by rw[←hPbody];exact hP
 have hPos:0<M.vol (Body (fun y:{y // S y}=>y.val) (fun _=>2)):=by rw[←hPbody];exact hPpos
 have hWetPower:=centroid_uniform_wet_upper sup M _ _ hBody cent hPos t ht hWet'
 rw[←hPbody] at hWetPower
 change power (M.vol W) n≤k*t*power (M.vol (PBody S)) d at hWetPower
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_right hWetPower (show 0≤b0*s by grind)
 have hne2:b0*s≠0:=by grind
 have hEq2:(k*t*power (M.vol (PBody S)) d)*(b0*s)=k*c*power (M.vol (PBody S)) d:=by unfold t;grind
 rw[hEq2] at hMul
 have h2:power (M.vol W) n*b0*s≤k*c*power (M.vol (PBody S)) d:=by grind
 exact multiplicity_power_algebra d (m:K) e o u0 s (M.vol W) b0 k c (M.vol (PBody S)) (M.vol (SymRegion S)) pc
   (R141AdmissibleCoupling.nat_nonneg m) he ho hu0 hs (M.nonneg _ hWet) hb0 hk hc (M.nonneg _ hP) hWpos hpc h1 h2 hPbound
end R141PolarGeometry
#print axioms R141PolarGeometry.polar_multiplicity_power

