
import R141WidthGroupAbsorption
import R141SymmetricSectionLift
import R141PolarMultiplicity
namespace R141CapWidth
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedDyadic R141WeightedNorm R141Dyadic R141SliceMain R141HullContinuity R141WetUpper R141SymmetricSection R141PolarGeometry R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
structure WidthData {d:Nat}(A:V (K:=K) d→Prop)(u:V (K:=K) d) where
 lowPoint:V (K:=K) d
 highPoint:V (K:=K) d
 low_mem:A lowPoint
 high_mem:A highPoint
 lower:∀x,A x→dot u lowPoint≤dot u x
 upper:∀x,A x→dot u x≤dot u highPoint
def width {d:Nat}{A:V (K:=K) d→Prop}{u:V (K:=K) d}(D:WidthData A u):K:=dot u D.highPoint-dot u D.lowPoint
noncomputable def width_data_from_max {d:Nat}(A:V (K:=K) d→Prop)(hMax:MaxLinear A)(u:V (K:=K) d):WidthData A u:=by
 let hF:LinearScalar (fun x=> -dot u x):=by
   constructor
   · intro x y;change -dot u (add x y)= -dot u x+ -dot u y;rw[dot_add];grind
   · intro c x;change -dot u (scale c x)=c*(-dot u x);rw[dot_scale];grind
 let p:=Classical.choose (hMax _ hF)
 let q:=Classical.choose (hMax _ (dot_linear u))
 have hp:=Classical.choose_spec (hMax _ hF)
 have hq:=Classical.choose_spec (hMax _ (dot_linear u))
 exact ⟨p,q,hp.1,hq.1,fun x hx=>by have h:=hp.2 x hx;grind,hq.2⟩
theorem width_nonnegative {d:Nat}{A:V (K:=K) d→Prop}{u:V (K:=K) d}(D:WidthData A u):0≤width D:=by
 have h:=D.lower D.highPoint D.high_mem
 unfold width;grind
theorem width_compare_homothety {d:Nat}(A B:V (K:=K) d→Prop)(u:V (K:=K) d)
 (DA:WidthData A u)(DB:WidthData B u)(v:V (K:=K) d)(lam:K)(hlam:0≤lam)
 (hSub:∀x,A x→TransSet v (DilSet lam B) x):
 width DA≤lam*width DB:=by
 obtain ⟨p,⟨a,ha,rfl⟩,hA⟩:=hSub DA.highPoint DA.high_mem
 obtain ⟨q,⟨b,hb,rfl⟩,hB⟩:=hSub DA.lowPoint DA.low_mem
 have h1:=DB.upper a ha
 have h2:=DB.lower b hb
 have h1m:=OrderedRing.mul_le_mul_of_nonneg_left h1 hlam
 have h2m:=OrderedRing.mul_le_mul_of_nonneg_left h2 hlam
 unfold width
 rw[hA,hB,dot_add,dot_add,dot_scale,dot_scale]
 grind
theorem width_compare_dilation {d:Nat}(A B:V (K:=K) d→Prop)(u:V (K:=K) d)
 (DA:WidthData A u)(DB:WidthData B u)(lam:K)(hlam:0≤lam)
 (hSub:∀x,A x→DilSet lam B x):width DA≤lam*width DB:=by
 apply width_compare_homothety A B u DA DB zeroV lam hlam
 intro x hx
 obtain ⟨y,hy,rfl⟩:=hSub x hx
 refine ⟨scale lam y,⟨y,hy,rfl⟩,?_⟩
 funext i;unfold add scale zeroV;grind
theorem cap_expanded_homothety {d:Nat}(A:V (K:=K) d→Prop)(hA:Convex A)
 (p u:V (K:=K) d)(hp:A p)(a lam:K)(hlam:1≤lam):
 ∀y,Capped A u (dot u p+lam*(a-dot u p)) y→
   TransSet (scale (1-lam) p) (DilSet lam (Capped A u a)) y:=by
 intro y hy
 have hi:0<lam⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hne:lam≠0:=by grind
 have hi1:lam⁻¹≤1:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hlam (by grind : 0≤lam⁻¹)
   grind
 let x:=mix lam⁻¹ y p
 have hx:A x:=hA y p _ (by grind) hi1 hy.1 hp
 have hxD:Capped A u a x:=by
   refine ⟨hx,?_⟩
   have h:=OrderedRing.mul_le_mul_of_nonneg_left hy.2 (show 0≤lam⁻¹ by grind)
   have e:lam⁻¹*(dot u p+lam*(a-dot u p))=lam⁻¹*dot u p+(a-dot u p):=by grind
   rw[e] at h
   unfold x;rw[dot_mix]
   grind
 refine ⟨scale lam x,⟨x,hxD,rfl⟩,?_⟩
 funext i;unfold x add scale mix;grind

theorem cap_width_compare (sup:SupExists (K:=K)){d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)
 (hAv:M.valid A)(hA:Convex A)(u dir:V (K:=K) d)(a:K)(ha:0≤a)
 (p:V (K:=K) d)(hp:A p)(hMin:∀x,A x→dot u p≤dot u x)
 (B:SymmetricData M (SymRegion A))(hBpos:0<M.vol (SymRegion A))
 (D:WidthData (Capped A u a) dir)(DB:WidthData (SymRegion A) dir)
 (s:K)(hs:0<s)(hVol:M.vol (Capped A u a)≤s):
 let k:=power (2:K)⁻¹ d
 let G:=4*coeffBound (K:=K) d*(k⁻¹+1)*k⁻¹
 width DB≤2*width D∧width D≤G*power (2:K) d*(s*(M.vol (SymRegion A))⁻¹)*width DB:=by
 let S:=SymRegion A
 let T:=Capped A u (dot u p+2*(a-dot u p))
 let k:=power (2:K)⁻¹ d
 let G:=4*coeffBound (K:=K) d*(k⁻¹+1)*k⁻¹
 let R:=power (2:K) d*s*(M.vol S)⁻¹
 have hk:0<k:=R141PoissonAnalytic.power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _
 have hG:0<G:=by
   have hi:0<k⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hk
   have hC:=coeff_positive (K:=K) d
   unfold G
   exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) hC) (by grind)) hi
 have hR:0<R:=OrderedRing.mul_pos (OrderedRing.mul_pos (R141PoissonAnalytic.power_positive _ (by grind) _) hs) (Field.IsOrdered.inv_pos_iff.mpr hBpos)
 obtain ⟨hTv,hTC,hDT,hST,hTvol⟩:=section_cap_doubled M A hAv hA u a ha p hp hMin
 have hSub:∀x,S x→TransSet (scale (1-2) p) (DilSet 2 (Capped A u a)) x:=by
   intro x hx
   exact cap_expanded_homothety A hA p u hp a 2 (by grind) x (hST x hx)
 have hLo:=width_compare_homothety S (Capped A u a) dir DB D (scale (1-2) p) 2 (by grind) hSub
 have hV:=OrderedRing.mul_le_mul_of_nonneg_left hVol (Std.le_of_lt (R141PoissonAnalytic.power_positive (2:K) (by grind) d))
 have hTR:M.vol T≤R*M.vol S:=by
   have h:=Std.le_trans hTvol hV
   have hNe:M.vol S≠0:=by grind
   have e:R*M.vol S=power (2:K) d*s:=by unfold R;grind
   rw[e];exact h
 have hCont:∀x,Capped A u a x→DilSet (G*R) S x:=by
   intro x hx
   exact cone_comparison sup M S T B.valid hTv hBpos B.convex B.symmetric B.delta B.delta_pos B.box B.maxima
     hTC hST x (hDT x hx) R hTR
 have hUp:=width_compare_dilation (Capped A u a) S dir D DB (G*R) (by exact Std.le_of_lt (OrderedRing.mul_pos hG hR)) hCont
 exact ⟨hLo,by unfold R at hUp;grind⟩
end R141CapWidth
#print axioms R141CapWidth.cap_width_compare

