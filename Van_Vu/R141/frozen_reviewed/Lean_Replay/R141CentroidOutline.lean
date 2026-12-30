
import R141CompleteCapNetGivenOutline
import R141PoissonFiniteExpectationVariance
namespace R141CentroidOutline
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked R141Admissible R141HullContinuity R141WetUpper R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def regionInd {d:Nat}(C A:V (K:=K) d→Prop)(x:{x // C x}):K:=open Classical in if A x.val then 1 else 0
structure VolumeCentroid {d:Nat}(M:AffineVolumeModel d K)(C:V (K:=K) d→Prop) where
 P:Expectation {x // C x} K
 coord_valid:∀i,P.valid (fun x=>x.val i)
 ind_valid:∀A,M.valid A→P.valid (regionInd C A)
 ind_mass:∀A,M.valid A→(∀x,A x→C x)→P.E (regionInd C A)=M.vol A/M.vol C
noncomputable def centroid {d:Nat}{M:AffineVolumeModel d K}{C:V (K:=K) d→Prop}(D:VolumeCentroid M C):V (K:=K) d:=
 fun i=>D.P.E (fun x=>x.val i)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem centroid_height {d:Nat}{M:AffineVolumeModel d K}{C:V (K:=K) d→Prop}(D:VolumeCentroid M C)(u:V (K:=K) d)(b:K):
 D.P.valid (fun x=>height u b x.val)∧D.P.E (fun x=>height u b x.val)=height u b (centroid D):=by
 let P:=D.P
 let F:Fin d→{x // C x}→K:=fun i x=>u i*x.val i
 have hv:∀i,P.valid (F i):=fun i=>P.scale _ _ (D.coord_valid i)
 have hs:P.valid (fun x=>sumV (fun i=>F i x)):=finite_sum_valid P.toDomain F hv
 have hE:=expectation_finite_sum P F hv
 have he:(fun i=>P.E (F i))=(fun i=>u i*centroid D i):=by
   funext i;unfold F centroid
   exact P.linear_scale _ _ (D.coord_valid i)
 unfold height dot
 refine ⟨P.add _ _ (P.const b) hs,?_⟩
 change P.E (fun x=>b+sumV (fun i=>F i x))=b+sumV (fun i=>u i*centroid D i)
 rw[P.linear_add _ _ (P.const b) hs,E_const P,hE,he]

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem centroid_height_nonneg {d:Nat}{M:AffineVolumeModel d K}{C:V (K:=K) d→Prop}(D:VolumeCentroid M C)
 (u:V (K:=K) d)(b:K)(h:∀x,C x→0≤height u b x):0≤height u b (centroid D):=by
 have hh:=centroid_height D u b
 have hM:=D.P.monotone (fun _=>0) _ (D.P.const 0) hh.1 (fun x=>h x.val x.property)
 rw[E_const D.P,hh.2] at hM
 exact hM
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem centroid_height_le {d:Nat}{M:AffineVolumeModel d K}{C:V (K:=K) d→Prop}(D:VolumeCentroid M C)
 (u:V (K:=K) d)(b h:K)(hh:∀x,C x→height u b x≤h):height u b (centroid D)≤h:=by
 have hE:=centroid_height D u b
 have hM:=D.P.monotone _ (fun _=>h) hE.1 (D.P.const h) (fun x=>hh x.val x.property)
 rw[E_const D.P,hE.2] at hM
 exact hM
theorem centroid_midpoint_height {d:Nat}{M:AffineVolumeModel d K}{C:V (K:=K) d→Prop}(D:VolumeCentroid M C)
 (hC:M.valid C)(hCv:Convex C)(hVol:0<M.vol C)
 (u:V (K:=K) d)(b:K)(h:∀x,C x→0≤height u b x)(y:V (K:=K) d)(hy:C y):
 height u b y≤(2*(power (2:K)⁻¹ d)⁻¹)*height u b (centroid D):=by
 classical
 let q:K:=(2:K)⁻¹
 let A:=TransSet (scale q y) (DilSet q C)
 have hq:0<q:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hq1:q≤1:=by unfold q;grind
 have hD:=M.dilate_valid q C (by grind) hC
 have hA:M.valid A:=M.trans_valid _ _ hD
 have hAS:∀x,A x→C x:=by
   intro x hx
   obtain ⟨w,⟨z,hz,rfl⟩,rfl⟩:=hx
   have e:add (scale q y) (scale q z)=mix q y z:=by funext i;unfold add scale mix q;grind
   rw[e]
   exact hCv y z q (by grind) hq1 hy hz
 have hHeight:∀x,A x→q*height u b y≤height u b x:=by
   intro x hx
   obtain ⟨w,⟨z,hz,rfl⟩,rfl⟩:=hx
   unfold height
   rw[dot_add,dot_scale,dot_scale]
   have hZ:=h z hz
   unfold height at hZ
   have hMul:=OrderedRing.mul_nonneg (show 0≤q by grind) hZ
   unfold q at *;grind
 have hMass:=D.ind_mass A hA hAS
 have hV:M.vol A=power q d*M.vol C:=by unfold A;rw[M.trans _ _ hD,M.dilate q C (by grind) hC]
 rw[hV] at hMass
 have hne:M.vol C≠0:=by grind
 have hMass':D.P.E (regionInd C A)=power q d:=by grind
 have hE:=centroid_height D u b
 have hP:=D.P.monotone (fun x=>q*height u b y*regionInd C A x) _ (D.P.scale _ _ (D.ind_valid A hA)) hE.1
   (by intro x;unfold regionInd;by_cases hx:A x.val
       · rw[if_pos hx];have hh:=hHeight x.val hx;grind
       · rw[if_neg hx];have hh:=h x.val x.property;grind)
 rw[D.P.linear_scale _ _ (D.ind_valid A hA),hMass',hE.2] at hP
 have hpow:0<power q d:=power_positive q hq d
 have hi:0<(power q d)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hpow
 have hh:=OrderedRing.mul_le_mul_of_nonneg_left hP (show 0≤2*(power q d)⁻¹ by grind)
 have hpne:power q d≠0:=by grind
 have e:(2*(power q d)⁻¹)*(q*height u b y*power q d)=height u b y:=by unfold q;grind
 rw[e] at hh
 exact hh

theorem centroid_outlined {A:Type}{d:Nat}{M:AffineVolumeModel d K}{C:V (K:=K) d→Prop}(D:VolumeCentroid M C)
 (hC:M.valid C)(hCv:Convex C)(hVol:0<M.vol C)
 (normal:A→V (K:=K) d)(off:A→K)(hSub:∀x,C x→Body normal off x):
 Body normal off (centroid D)∧∀y,C y→Outlined normal off (centroid D) (2*(power (2:K)⁻¹ d)⁻¹) y:=by
 let q:K:=(2:K)⁻¹
 let r:=2*(power q d)⁻¹
 have hq:0<q:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hp:=power_positive q hq d
 have hr:0<r:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr hp)
 have hq1:q≤1:=by unfold q;grind
 have hpow1:∀n,power q n≤1:=by
   intro n;induction n with
   |zero=>unfold power;grind
   |succ n ih=>
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left ih (show 0≤q by grind)
     unfold power;grind
 have hinv:1≤(power q d)⁻¹:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right (hpow1 d) (show 0≤(power q d)⁻¹ by exact Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
   have hne:power q d≠0:=by grind
   grind
 have hr1:1≤r:=by unfold r;grind
 have hB:Body normal off (centroid D):=fun a=>centroid_height_nonneg D (normal a) (off a) (fun x hx=>hSub x hx a)
 refine ⟨hB,?_⟩
 intro y hy a
 have hg:=hB a
 have hy0:=hSub y hy a
 have hh:=centroid_midpoint_height D hC hCv hVol (normal a) (off a) (fun x hx=>hSub x hx a) y hy
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_right hr1 hg
 rw[height_sub _ _ _ (off a)]
 change -r*height (normal a) (off a) (centroid D)≤height (normal a) (off a) y-height (normal a) (off a) (centroid D)∧
   height (normal a) (off a) y-height (normal a) (off a) (centroid D)≤r*height (normal a) (off a) (centroid D)
 grind
end R141CentroidOutline
#print axioms R141CentroidOutline.centroid_height
#print axioms R141CentroidOutline.centroid_midpoint_height
#print axioms R141CentroidOutline.centroid_outlined

namespace R141CentroidOutline
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked R141Admissible R141HullContinuity R141WetUpper R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem cap_height_convex {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(a:A)(h:K):
 Convex (CapHeight normal off a h):=by
 intro x y t ht ht1 hx hy
 refine ⟨body_convex normal off x y t ht ht1 hx.1 hy.1,?_⟩
 have hx':=hx.2
 have hy':=hy.2
 unfold height at *
 rw[dot_mix]
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hx' ht
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hy' (show 0≤1-t by grind)
 grind
theorem centroid_cap_outline {A:Type}{d:Nat}(M:AffineVolumeModel d K)(normal:A→V (K:=K) d)(off:A→K)
 (a:A)(h:K)(hBody:M.valid (Body normal off))
 (D:VolumeCentroid M (CapHeight normal off a h))(hVol:0<M.vol (CapHeight normal off a h)):
 CapHeight normal off a h (centroid D)∧
 ∀y,CapHeight normal off a h y→Outlined normal off (centroid D) (2*(power (2:K)⁻¹ d)⁻¹) y:=by
 have e:CapHeight normal off a h=Capped (Body normal off) (normal a) (h-off a):=by
   funext x;apply propext;unfold CapHeight Capped height;grind
 have hCv:M.valid (CapHeight normal off a h):=by rw[e];exact M.cap_valid _ hBody _ _
 obtain ⟨hB,hO⟩:=centroid_outlined D hCv (cap_height_convex normal off a h) hVol normal off (fun x hx=>hx.1)
 exact ⟨⟨hB,centroid_height_le D (normal a) (off a) h (fun x hx=>hx.2)⟩,hO⟩
theorem full_cap_net_centroid {A I:Type}{d:Nat}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)
 (normal:A→V (K:=K) d)(off:A→K)(hBody:M.valid (Body normal off))(R:K)(hR:0≤R)(hBox:Box R (Body normal off))
 (a:I→A)(h:I→K)(p:I→V (K:=K) d)(slo shi:K)(hslo:0<slo)
 (data:∀i,VolumeCentroid M (CapHeight normal off (a i) (h i)))
 (hCapVol:∀i,slo≤M.vol (CapHeight normal off (a i) (h i))∧M.vol (CapHeight normal off (a i) (h i))≤shi)
 (hSupport:∀i,Body normal off (p i)∧height (normal (a i)) (off (a i)) (p i)=0):
 let g:=fun i=>centroid (data i)
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 ∃l:List I,∃grid:(j:I)→List {z:V (K:=K) d // TransSet (g j) (DilSet 4 (Shape normal off (g j))) z},
 let ell:=power (2:K)⁻¹ d*(slo/power r d)
 DisjointList (fun i x=>HalfShape normal off (g i) x∧CapHeight normal off (a i) (h i) x) l∧
 (∀j,j∈l→ell≤2*M.vol (fun x=>HalfShape normal off (g j) x∧CapHeight normal off (a j) (h j) x))∧
 (∀j,j∈l→M.vol (CapHeight normal off (a j) ((3*r+3)*h j))≤power (3*r+3) d*shi)∧
 (∀j,((grid j).length:K)≤power (97:K) d)∧
 (∀j z,power (12:K)⁻¹ d*ell≤M.vol (TestBody normal off (g j) z))∧
 (∀i,∃j,j∈l∧∃z,z∈grid j∧
    (∀y,CapHeight normal off (a i) (h i) y→CapHeight normal off (a j) ((3*r+3)*h j) y)∧
    (∀x,TestBody normal off (g j) z.val x→CapHeight normal off (a i) (h i) x)):=by
 let g:=fun i=>centroid (data i)
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 have hr:0<r:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) d))
 have hC:∀i,CapHeight normal off (a i) (h i) (g i)∧∀y,CapHeight normal off (a i) (h i) y→Outlined normal off (g i) r y:=by
   intro i
   exact centroid_cap_outline M normal off (a i) (h i) hBody (data i) (by have h:= (hCapVol i).1;grind)
 exact full_cap_net_given_center_outline sup M normal off hBody R hR hBox a h g p r slo shi hr hslo
   (fun i=>(hC i).1) (fun i=>(hC i).2) hCapVol hSupport
end R141CentroidOutline
#print axioms R141CentroidOutline.centroid_cap_outline
#print axioms R141CentroidOutline.full_cap_net_centroid

