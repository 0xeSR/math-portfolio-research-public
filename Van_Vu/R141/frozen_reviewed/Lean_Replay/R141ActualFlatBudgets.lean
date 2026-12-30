import R141ActualFamilyMoments
import R141ActualFixedCLT
namespace R141ActualFlatBudgets
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement R141GeneralWeightedStep R141ActualIntervalBase R141IntervalBase R141WeightedRecursive R141CutoffMoments R141ActualCapMetadataV2 R141ActualFamilyMoments R141ActualScaleCount R141ScaleLocalization R141CapCutVolume
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def familyCount (sup:SupExists (K:=K))(d:Nat):K:=4*familySecond sup d+1
def familyKappa (d:Nat):K:=(bigMassConstant (K:=K) d)⁻¹
structure ActualFlatBudget {A:Type}{d:Nat}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)
 (normal:A→V (K:=K) d)(off:A→K)(P:Volume (V (K:=K) d) K)(t lam VN:K)(J:Nat) where
 q:Nat
 q_eq:q=97^d
 q_pos:0<q
 m:Fin (J+1)→Nat
 Dflat:(i:Fin (J+1))→Fin (m i)→V (K:=K) d→Prop
 test:(i:Fin (J+1))→Fin (m i)→Fin q→V (K:=K) d→Prop
 cover:∀j:Fin (J+1),∀u a,scaleHeight t j.val/2≤M.vol (Capped (Body normal off) u a)→M.vol (Capped (Body normal off) u a)≤scaleHeight t j.val→
   ∃i:Fin (m j),∃k:Fin q,(∀x,test j i k x→Capped (Body normal off) u a x)∧(∀x,Capped (Body normal off) u a x→Dflat j i x)
 D_valid:∀i j,M.valid (Dflat i j)
 test_valid:∀i j k,M.valid (test i j k)
 test_sub:∀i j k x,test i j k x→Body normal off x
 count:∀i,(m i:K)≤familyCount sup d*VN*power (2:K) i.val
 test_mass:∀i j k,testMassConstant (K:=K) d*power (2:K) i.val≤M.vol (test i j k)*lam
 mass:∀i j,vol P (Dflat i j)≤bigMassConstant (K:=K) d*t*power (2:K) i.val
 moment2:∀i,P.I (fun x=>countSet (K:=K) (Dflat i) x*countSet (Dflat i) x)≤familySecond sup d*(m i:K)*t*power (2:K) i.val
 momentP:∀i,P.I (fun x=>pPow sup d (countSet (K:=K) (Dflat i) x))≤familyHigher sup d*(m i:K)*t*power (2:K) i.val
 p_valid:∀i,P.valid (fun x=>pPow sup d (countSet (K:=K) (Dflat i) x))
 n:Nat
 n_pos:0<n
 n_lower:familyKappa (K:=K) d*VN≤(n:K)
 u:Fin n→V (K:=K) d
 a:Fin n→K
 nonzero:∀i,∃j,u i j≠0
 cap_mass:∀i,t/2≤M.vol (Capped (Body normal off) (u i) (a i))∧M.vol (Capped (Body normal off) (u i) (a i))≤t
 cent:∀i,VolumeCentroid M (Body (capNorm normal (u i)) (capOff off (a i)))
 eta:Fin n→K
 eta_pos:∀i,0<eta i
 inner:∀i,ContainsBox (eta i) (capShape normal off (u i) (a i) (centroid (cent i)))
 disjoint:∀i j,i≠j→∀x,(HalfShape normal off (centroid (cent i)) x∧Capped (Body normal off) (u i) (a i) x)→
       ¬(HalfShape normal off (centroid (cent j)) x∧Capped (Body normal off) (u j) (a j) x)
theorem scale_count_arithmetic (t V B z m:K)(ht:0<t)(hV:0≤V)(hz:0≤z)
 (h:m≤4*B*(t*V)*(t*z)*(t*t)⁻¹):m≤(4*B+1)*V*z:=by
 have hTpos:0<t*t:=OrderedRing.mul_pos ht ht
 have hT:t*t≠0:=by grind
 have hEq:4*B*(t*V)*(t*z)*(t*t)⁻¹=4*B*V*z:=by grind
 rw[hEq] at h
 have hP:0≤V*z:=OrderedRing.mul_nonneg hV hz
 grind
theorem test_mass_arithmetic (c t z lam a:K)(hLam:0≤lam)(hLT:lam*t=1)(h:c*(t*z)≤a):
 c*z≤a*lam:=by
 have H:=OrderedRing.mul_le_mul_of_nonneg_right h hLam
 have he:c*(t*z)*lam=c*z:=by grind
 rwa[he] at H
set_option maxHeartbeats 1000000 in
theorem actual_flat_budget (sup:SupExists (K:=K)){A:Type}{d J:Nat}
 (M:AffineVolumeModel (d+1) K)(normal:A→V (K:=K) (d+1))(off:A→K)(hBody:M.valid (Body normal off))
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R (Body normal off))(F:SliceVolumeModel (d+1) K R C)(MF:SliceAgreement M R C F)
 (P:Volume (V (K:=K) (d+1)) K)(model:ActualMomentModel sup M normal off P)
 (hAgree:∀B,M.valid B→(∀x,B x→Body normal off x)→P.valid (indicator B)∧vol P B=M.vol B)
 (x0:V (K:=K) (d+1))(hx0:Body normal off x0)
 (t lam VN:K)(ht:0<t)(hLam:1≤lam)(hLT:lam*t=1)(hVN:1≤VN)
 (hTop:scaleHeight t J<M.vol (Body normal off))
 (hWet:M.valid (Wet M (Body normal off) t))(hV:t*VN=M.vol (Wet M (Body normal off) t))
 (hCent:∀u a,0<M.vol (Capped (Body normal off) u a)→Nonempty (VolumeCentroid M (Capped (Body normal off) u a)))
 (hSym:∀u a (D:VolumeCentroid M (Body (capNorm normal u) (capOff off a))),0<M.vol (Capped (Body normal off) u a)→Nonempty (SymmetricData M (capShape normal off u a (centroid D)))):
 Nonempty (ActualFlatBudget sup M normal off P t lam VN J):=by
 classical
 let n:=d+1
 let A0:=Body normal off
 let s:=fun i:Fin (J+1)=>scaleHeight t i.val
 have hs:∀i,0<s i:=fun i=>OrderedRing.mul_pos ht (power_positive _ (by grind) _)
 have hst:∀i,t≤s i:=by
   intro i
   have hP:=power_monotone (1:K) 2 (by grind) (by grind) i.val
   rw[power_one] at hP
   have hM:=OrderedRing.mul_le_mul_of_nonneg_left hP (show 0≤t by grind)
   unfold s scaleHeight
   grind
 have hsA:∀i,s i<M.vol A0:=by
   intro i
   have hP:=power_index_antitone ((2:K)⁻¹) (Field.IsOrdered.inv_pos_iff.mpr (by grind)) (by grind) i.val J (by have h:=i.isLt;omega)
   rw[R141PositiveRoots.power_inverse (2:K) (by grind),R141PositiveRoots.power_inverse (2:K) (by grind)] at hP
   have hi:0<(power (2:K) J)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (power_positive _ (by grind) _)
   have hI:=inverse_order (power (2:K) J)⁻¹ (power (2:K) i.val)⁻¹ hi hP
   have he:((power (2:K) i.val)⁻¹)⁻¹=power (2:K) i.val:=by grind
   have he':((power (2:K) J)⁻¹)⁻¹=power (2:K) J:=by grind
   rw[he,he'] at hI
   have hM:=OrderedRing.mul_le_mul_of_nonneg_left hI (show 0≤t by grind)
   exact Std.lt_of_le_of_lt hM hTop
 have h_tA:t<M.vol A0:=Std.lt_of_le_of_lt (hst ⟨0,by omega⟩) (hsA ⟨0,by omega⟩)
 let ExistsFamily:=fun i=>actual_scale_family_with_metadata sup M normal off hBody R hR hBox x0 hx0 (s i) (hs i) (hsA i) hCent
 let E:=fun i=>Classical.choose (ExistsFamily i)
 let b:=fun i=>Classical.choose (Classical.choose_spec (ExistsFamily i))
 let p:=fun i=>Classical.choose (Classical.choose_spec (Classical.choose_spec (ExistsFamily i)))
 have hMeta:=fun i=>Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ExistsFamily i)))
 let q:=97^n
 have hq:0<q:=by unfold q;exact Nat.pow_pos (by omega)
 have hqCast:(q:K)=power (97:K) n:=by
   have H:=nat_power_cast (K:=K) 97 n
   have e:((97:Nat):K)=97:=by grind
   rw[e] at H
   exact H
 have hPad:=fun i=>padded_family_valid M normal off hBody (s i) (hs i) (Std.le_of_lt (hsA i)) (E i) q (Std.le_of_eq hqCast.symm)
 have hMom:=fun i=>actual_family_moments sup M normal off hBody P model (s i) (hs i) (E i) (b i) (p i) (hMeta i).1 (hMeta i).2.1
 let e0:Fin (J+1):=⟨0,by omega⟩
 have hS0:s e0=t:=by unfold s e0 scaleHeight;change t*1=t;grind
 let E0:=E e0
 have hN0:familyKappa (K:=K) n*VN≤(E0.m:K):=by
   have hWet0:M.valid (Wet M A0 (s e0)):=by rw[hS0];exact hWet
   have hV0:s e0*VN=M.vol (Wet M A0 (s e0)):=by rw[hS0];exact hV
   exact actual_family_lower_count sup M normal off hBody R C hR hC hBox F MF P hAgree (s e0) VN (hs e0) (hsA e0) hWet0 hV0 E0
 have hNpos:0<E0.m:=by
   have hκ:0<familyKappa (K:=K) n:=Field.IsOrdered.inv_pos_iff.mpr (cap_constants (K:=K) n).1
   have hpos:=OrderedRing.mul_pos hκ (show 0<VN by grind)
   by_cases h:E0.m=0
   · rw[h] at hN0;grind
   · omega
 let cent:=fun i:Fin E0.m=>cast (congrArg (VolumeCentroid M) (body_cap_eq normal off (E0.u i) (E0.a i)).symm) (E0.cent i)
 have hCentEq:∀i,centroid (cent i)=centroid (E0.cent i):=by
   intro i
   exact centroid_transport M _ _ (body_cap_eq normal off (E0.u i) (E0.a i)) (E0.cent i)
 have hCap0:∀i,t/2≤M.vol (Capped A0 (E0.u i) (E0.a i))∧M.vol (Capped A0 (E0.u i) (E0.a i))≤t:=by
   intro i
   have H:=E0.cap_mass i
   exact ⟨Std.le_trans (Std.le_of_eq (congrArg (fun z:K=>z/2) hS0.symm)) H.1,Std.le_trans H.2 (Std.le_of_eq hS0)⟩
 let core:=fun i:Fin E0.m=>Classical.choice (hSym (E0.u i) (E0.a i) (cent i) (Std.lt_of_lt_of_le (show 0<t/2 by grind) (hCap0 i).1))
 refine ⟨{q:=q,q_eq:=rfl,q_pos:=hq,m:=fun i=>(E i).m,Dflat:=fun i=>(E i).big,test:=fun i=>paddedTest (E i) q,cover:=fun i=>(hPad i).2.2.2,D_valid:=fun i=>(E i).big_valid,test_valid:=fun i=>(hPad i).1,test_sub:=fun i=>(hPad i).2.1, count:=?_,test_mass:=?_,mass:=?_,moment2:=?_,momentP:=?_,p_valid:=?_,n:=E0.m,n_pos:=hNpos,n_lower:=hN0,u:=E0.u,a:=E0.a,nonzero:=E0.nonzero,cap_mass:=hCap0,cent:=cent,eta:=fun i=>(core i).delta,eta_pos:=fun i=>(core i).delta_pos,inner:=fun i=>(core i).box,disjoint:=?_}⟩
 · intro i
   have hc:=family_moment_constants_nonneg sup n (by omega)
   have H:=actual_wet_scale_count_local sup M A0 hBody (body_convex _ _) R C hR hC hBox F MF P hAgree t (s i) (familySecond sup n) ht h_tA (hst i) (Std.le_of_lt (hs i)) hc.1
     (E i).u (E i).a (E i).big hWet (E i).big_valid (E i).big_sub (E i).big_original (fun j=>((E i).cap_mass j).1) (E i).nonzero (hMom i).1
   rw[←hV] at H
   change ((E i).m:K)≤4*familySecond sup n*(t*VN)*(t*power (2:K) i.val)*(t*t)⁻¹ at H
   exact scale_count_arithmetic t VN _ _ _ ht (by grind) (Std.le_of_lt (power_positive _ (by grind) _)) H
 · intro i j k
   have H: testMassConstant (K:=K) n*s i≤M.vol (paddedTest (E i) q j k):=(hPad i).2.2.1 j k
   exact test_mass_arithmetic _ t _ lam _ (by grind) hLT H
 · intro i j
   rw[(hAgree _ ((E i).big_valid j) ((E i).big_sub j)).2]
   have H:= (E i).big_mass j
   change M.vol ((E i).big j)≤bigMassConstant (K:=K) n*s i at H
   change M.vol ((E i).big j)≤bigMassConstant (K:=K) n*(t*power (2:K) i.val) at H
   rwa[←Semiring.mul_assoc] at H
 · intro i
   have H:=(hMom i).1
   change P.I (fun x=>countSet (K:=K) (E i).big x*countSet (E i).big x)≤familySecond sup n*((E i).m:K)*(t*power (2:K) i.val) at H
   rwa[←Semiring.mul_assoc] at H
 · intro i
   have H:=(hMom i).2
   change P.I (fun x=>pPow sup n (countSet (K:=K) (E i).big x))≤familyHigher sup n*((E i).m:K)*(t*power (2:K) i.val) at H
   rwa[←Semiring.mul_assoc] at H
 · intro i
   have he:(E i).big=(fun j=>Capped A0 ((E i).u j) (b i j)):=funext (hMeta i).1
   rw[he];exact model.p_count_valid _ _ _
 · intro i j hij x hx hy
   rw[hCentEq] at hx hy
   exact E0.half_disjoint i j hij x hx hy
end R141ActualFlatBudgets
#print axioms R141ActualFlatBudgets.actual_flat_budget

