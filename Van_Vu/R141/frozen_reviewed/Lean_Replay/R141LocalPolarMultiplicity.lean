import R141PolarMultiplicityCentroidCaps
namespace R141LocalPolarMultiplicity
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper R141AffineFrame R141CentroidOutline R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet R141PolarGeometry
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
structure LocalPolarVolumeAgreement {d:Nat}(M:AffineVolumeModel d K)(P:Volume (V (K:=K) d) K)(S:V (K:=K) d→Prop) where
 agree:∀B,M.valid B→(∀x,B x→S x∨PBody S x)→P.valid (indicator B)∧vol P B=M.vol B
theorem polar_multiplicity_power_local (sup:SupExists (K:=K)){d m:Nat}(M:AffineVolumeModel (d+1) K)(L:LinearVolume M)
 (P:Volume (V (K:=K) (d+1)) K)
 (S:V (K:=K) (d+1)→Prop)(A:LocalPolarVolumeAgreement M P S)(hS:Convex S)(h0:S zeroV)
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
      (fun i=>(A.agree _ (hPart i) (fun x hx=>Or.inl (hpart i x hx).1)).1) (fun i=>(A.agree _ (hStar i) (fun x hx=>Or.inl hx.1)).1) (lo*s) (hi*s) hloS (by grind)
      (fun i=>by rw[(A.agree _ (hPart i) (fun x hx=>Or.inl (hpart i x hx).1)).2];exact hPartVol i)
      (fun i=>by rw[(A.agree _ (hStar i) (fun x hx=>Or.inl hx.1)).2];exact hStarVol i) p
   have hne:lo*s≠0:=by grind
   have heq:(hi*s)*(lo*s)⁻¹=o:=by unfold o;grind
   rwa[heq] at hh
 have hWetSub:∀x,W x→S x∨PBody S x:=by
   intro x hx
   obtain ⟨u,a,hx,_⟩:=hx
   exact Or.inr hx.1
 have hESub:∀i x,EBody S (u i) x→S x∨PBody S x:=fun i x hx=>hWetSub x (hSub i x hx)
 have hCount:=integrated_multiplicity P (fun i=>EBody S (u i)) W
   (fun i=>(A.agree _ (hE i) (hESub i)).1) (A.agree _ hWet hWetSub).1 hSub o (e*(u0*s)⁻¹) ho hOverlap
   (fun i=>by rw[(A.agree _ (hE i) (hESub i)).2];exact hEL i)
 rw[(A.agree _ hWet hWetSub).2] at hCount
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
theorem polar_multiplicity_centroid_caps_local (sup:SupExists (K:=K)){A:Type}{d m:Nat}(M:AffineVolumeModel (d+1) K)(L:LinearVolume M)
 (P:Volume (V (K:=K) (d+1)) K)
 (normal:A→V (K:=K) (d+1))(off:A→K)
 (V0:LocalPolarVolumeAgreement M P (Body normal off))(hS:M.valid (Body normal off))(h0:Body normal off zeroV)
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
 exact polar_multiplicity_power_local sup M L P S V0 (body_convex normal off) h0 sym hWpos hP hPpos cent
   u b a part B U ha hpart hdis hPart (fun i=>M.cap_valid _ hS _ _) hE hu
   (fun i=>(hD1 i).1) (fun i=>(hD1 i).2.1) data1 hUdata (fun i=>(hD3 i).1)
   s lo hi b0 u0 hs hlo hhi hb0 hu0 hPartVol hStarVol hBvol hUvol hWet

end R141LocalPolarMultiplicity
#print axioms R141LocalPolarMultiplicity.polar_multiplicity_power_local
#print axioms R141LocalPolarMultiplicity.polar_multiplicity_centroid_caps_local

