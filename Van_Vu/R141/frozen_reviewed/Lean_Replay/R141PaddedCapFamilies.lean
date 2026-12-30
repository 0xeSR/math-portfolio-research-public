import R141ActualCapFamilies
import R141PositiveRootsDyadic
import R141MarkedOccupancy
namespace R141PaddedCapFamilies
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141CapCutVolume R141ScaleLocalization R141ActualScaleCount R141ScaleCount R141FlattenScaleNet SmartMatrixLimit SmartCompactSequence KenyonRealRootStability R141ActualCapFamilies R141MarkedOccupancy R141PositiveRoots
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def capDilation (d:Nat):K:=3*(2*(power (2:K)⁻¹ d)⁻¹)+3
def bigMassConstant (d:Nat):K:=power (capDilation (K:=K) d) d
def testMassConstant (d:Nat):K:=power (12:K)⁻¹ d*power (2:K)⁻¹ d*((2:K)⁻¹*(power (2*(power (2:K)⁻¹ d)⁻¹) d)⁻¹)
theorem cap_constants (d:Nat):0<bigMassConstant (K:=K) d∧0<testMassConstant (K:=K) d∧testMassConstant (K:=K) d≤1:=by
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 have hp2:0<power (2:K)⁻¹ d:=R141PoissonAnalytic.power_positive _ (by grind) _
 have hp12:0<power (12:K)⁻¹ d:=R141PoissonAnalytic.power_positive _ (by grind) _
 have hp21:=power_monotone ((2:K)⁻¹) 1 (by grind) (by grind) d
 have hp121:=power_monotone ((12:K)⁻¹) 1 (by grind) (by grind) d
 rw[power_one] at hp21 hp121
 have hR:1≤r:=by
   have hI:=inverse_order (power (2:K)⁻¹ d) 1 hp2 hp21
   unfold r
   grind
 have hr:0<r:=by grind
 have hpr:=R141PoissonAnalytic.power_positive r hr d
 have hpr1:=power_monotone (1:K) r (by grind) hR d
 rw[power_one] at hpr1
 have hI:=inverse_order (1:K) (power r d) (by grind) hpr1
 have hi:0<(power r d)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hpr
 have hSmall:0<(2:K)⁻¹*(power r d)⁻¹:=OrderedRing.mul_pos (by grind) hi
 have hSmallU:(2:K)⁻¹*(power r d)⁻¹≤1:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_left hI (show 0≤(2:K)⁻¹ by grind)
   grind
 have hPos:=OrderedRing.mul_pos (OrderedRing.mul_pos hp12 hp2) hSmall
 have hUp:=OrderedRing.mul_le_mul_of_nonneg_right hp121 (Std.le_of_lt hp2)
 have hUp2:=OrderedRing.mul_le_mul_of_nonneg_right (show power (12:K)⁻¹ d*power (2:K)⁻¹ d≤1 by grind) (Std.le_of_lt hSmall)
 refine ⟨R141PoissonAnalytic.power_positive _ (show 0<capDilation (K:=K) d by change 0<3*r+3;grind) _,hPos,?_⟩
 change power (12:K)⁻¹ d*power (2:K)⁻¹ d*((2:K)⁻¹*(power r d)⁻¹)≤1
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem test_constant_scale (d:Nat)(s:K):
 testMassConstant (K:=K) d*s=power (12:K)⁻¹ d*(power (2:K)⁻¹ d*((s/2)/power (2*(power (2:K)⁻¹ d)⁻¹) d)):=by
 unfold testMassConstant
 grind
noncomputable def paddedTest {A:Type}{d:Nat}{M:AffineVolumeModel d K}{normal:A→V (K:=K) d}{off:A→K}{s:K}
 (F:ActualScaleFamily M normal off s)(q:Nat)(i:Fin F.m)(k:Fin q):V (K:=K) d→Prop:=
 open Classical in if h:k.val<(F.tests i).length then (F.tests i).get ⟨k.val,h⟩ else Body normal off
theorem cast_length_bound (a b:Nat)(h:(a:K)≤(b:K)):a≤b:=by
 by_cases h':a≤b
 · exact h'
 · have hh:b+1≤a:=by omega
   have hC:=nat_le (K:=K) hh
   grind
theorem padded_family_valid {A:Type}{d:Nat}(M:AffineVolumeModel d K)(normal:A→V (K:=K) d)(off:A→K)(hBody:M.valid (Body normal off))(s:K)(hs:0<s)(hsA:s≤M.vol (Body normal off))
 (F:ActualScaleFamily M normal off s)(q:Nat)(hq:power (97:K) d≤(q:K)):
 (∀i k,M.valid (paddedTest F q i k))∧(∀i k x,paddedTest F q i k x→Body normal off x)∧
 (∀i k,testMassConstant (K:=K) d*s≤M.vol (paddedTest F q i k))∧
 (∀u a,s/2≤M.vol (Capped (Body normal off) u a)→M.vol (Capped (Body normal off) u a)≤s→
   ∃i k,(∀x,paddedTest F q i k x→Capped (Body normal off) u a x)∧(∀x,Capped (Body normal off) u a x→F.big i x)):=by
 classical
 have hLength:∀i,(F.tests i).length≤q:=fun i=>cast_length_bound _ _ (Std.le_trans (F.test_count i) hq)
 have hC:=cap_constants (K:=K) d
 have hBodyMass:testMassConstant (K:=K) d*s≤M.vol (Body normal off):=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hC.2.2 (Std.le_of_lt hs)
   exact Std.le_trans (by grind) hsA
 refine ⟨?_,?_,?_,?_⟩
 · intro i k;unfold paddedTest;split
   · exact F.test_valid i _ (List.get_mem _ _)
   · exact hBody
 · intro i k;unfold paddedTest;split
   · exact F.test_sub i _ (List.get_mem _ _)
   · exact fun _ h=>h
 · intro i k;unfold paddedTest;split
   · rw[test_constant_scale];exact F.test_mass i _ (List.get_mem _ _)
   · exact hBodyMass
 · intro u a hlo hhi
   obtain ⟨i,T,hT,hIn,hBig⟩:=F.cover u a hlo hhi
   obtain ⟨k,hk⟩:=List.mem_iff_get.mp hT
   let z:Fin q:=⟨k.val,by have h:=k.isLt;have hl:=hLength i;omega⟩
   have hz:z.val<(F.tests i).length:=k.isLt
   refine ⟨i,z,?_,hBig⟩
   unfold paddedTest
   rw[dif_pos hz]
   exact fun x hx=>hIn x (by rw[←hk];exact hx)
theorem actual_family_zero_cover (sup:SupExists (K:=K)){A:Type}{d:Nat}(M:AffineVolumeModel d K)
 (normal:A→V (K:=K) d)(off:A→K)(hAv:M.valid (Body normal off))
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R (Body normal off))(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (t:K)(ht:0<t)(htA:t<M.vol (Body normal off))(E:ActualScaleFamily M normal off t):
 ∀x,Wet M (Body normal off) t x→∃i,E.big i x:=by
 intro x hx
 obtain ⟨u,a,hx,hVol⟩:=hx
 have hNorm:u≠zeroV:=by
   intro hEq
   have hzero:∀y,dot u y=0:=by
     intro y;rw[hEq];rw[dot_comm];unfold dot zeroV
     have he:(fun i=>y i*(0:K))=(fun _=>0):=by funext i;grind
     rw[he,sum_zero]
   have ha:0≤a:=by have h:=hx.2;rw[hzero] at h;exact h
   have hE:Capped (Body normal off) u a=Body normal off:=by
     funext y;apply propext;constructor
     · exact fun h=>h.1
     · intro hy;refine ⟨hy,?_⟩;rw[hzero];exact ha
   rw[hE] at hVol
   grind
 have hI:∃i:Fin d,u i≠0:=by
   apply Classical.byContradiction
   intro hn;apply hNorm;funext i
   by_cases he:u i=0
   · exact he
   · exact False.elim (hn ⟨i,he⟩)
 obtain ⟨i,hi⟩:=hI
 obtain ⟨b,hb,hbV⟩:=cap_resize_up sup M (Body normal off) hAv (body_convex normal off) R C hR hC hBox F MF u i hi a t ht htA hVol
 obtain ⟨j,T,hT,hIn,hBig⟩:=E.cover u b (by rw[hbV];grind) (by rw[hbV];exact Std.le_refl _)
 exact ⟨j,hBig x ⟨hx.1,Std.le_trans hx.2 hb⟩⟩
theorem cancel_family_count (B t VN m:K)(ht:0<t)(hB:0<B)(h:t*VN≤m*B*t):B⁻¹*VN≤m:=by
 have hI:0<(t*B)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos ht hB)
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hI)
 rw[Field.inv_mul] at hM
 have e1:t*VN*(t⁻¹*B⁻¹)=B⁻¹*VN:=by grind
 have e2:m*B*t*(t⁻¹*B⁻¹)=m:=by grind
 rwa[e1,e2] at hM
theorem actual_family_lower_count (sup:SupExists (K:=K)){A:Type}{d:Nat}(M:AffineVolumeModel d K)
 (normal:A→V (K:=K) d)(off:A→K)(hAv:M.valid (Body normal off))
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R (Body normal off))(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (P:Volume (V (K:=K) d) K)
 (hAgree:∀B,M.valid B→(∀x,B x→Body normal off x)→P.valid (indicator B)∧vol P B=M.vol B)
 (t VN:K)(ht:0<t)(htA:t<M.vol (Body normal off))(hWet:M.valid (Wet M (Body normal off) t))
 (hV:t*VN=M.vol (Wet M (Body normal off) t))(E:ActualScaleFamily M normal off t):
 (bigMassConstant (K:=K) d)⁻¹*VN≤(E.m:K):=by
 have hSub:∀x,Wet M (Body normal off) t x→Body normal off x:=by intro x hx;obtain ⟨u,a,hx,_⟩:=hx;exact hx.1
 have hCover:=actual_family_zero_cover sup M normal off hAv R C hR hC hBox F MF t ht htA E
 have hD:∀i,P.valid (indicator (E.big i)):=fun i=>(hAgree _ (E.big_valid i) (E.big_sub i)).1
 have hB:∀i,vol P (E.big i)≤bigMassConstant (K:=K) d*t:=by
   intro i
   rw[(hAgree _ (E.big_valid i) (E.big_sub i)).2]
   exact E.big_mass i
 have h:=lower_scale_count P (Wet M (Body normal off) t) E.big (hAgree _ hWet hSub).1 hD hCover (bigMassConstant (K:=K) d) t hB
 rw[(hAgree _ hWet hSub).2,←hV] at h
 exact cancel_family_count _ _ _ _ ht (cap_constants (K:=K) d).1 h
theorem actual_wet_scale_count_local (sup:SupExists (K:=K)){d m:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hA:Convex A)
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (P:Volume (V (K:=K) d) K)
 (hAgree:∀B,M.valid B→(∀x,B x→A x)→P.valid (indicator B)∧vol P B=M.vol B)
 (t s B:K)(ht:0<t)(_htA:t<M.vol A)(hst:t≤s)(hs:0≤s)(hB:0≤B)
 (u:Fin m→V (K:=K) d)(a:Fin m→K)(D:Fin m→V (K:=K) d→Prop)
 (hWet:M.valid (Wet M A t))(hD:∀i,M.valid (D i))(hDsub:∀i x,D i x→A x)
 (hOrig:∀i x,Capped A (u i) (a i) x→D i x)
 (hCap:∀i,s/2≤M.vol (Capped A (u i) (a i)))
 (hNonzero:∀i,∃j:Fin d,u i j≠0)
 (hL2:P.I (fun x=>countSet (K:=K) D x*countSet D x)≤B*(m:K)*s):
 (m:K)≤4*B*M.vol (Wet M A t)*s*(t*t)⁻¹:=by
 classical
 have hSmall:∀i,∃b,b≤a i∧M.vol (Capped A (u i) b)=t/2:=by
   intro i
   obtain ⟨j,hj⟩:=hNonzero i
   obtain ⟨b,hb,hv⟩:=cap_resize_down sup M A hAv hA R C hR hC hBox F MF (u i) j hj (a i) (t/2) (by grind) (by have h:=hCap i;grind)
   exact ⟨b,hb,hv⟩
 let b:=fun i=>Classical.choose (hSmall i)
 have hb:∀i,b i≤a i∧M.vol (Capped A (u i) (b i))=t/2:=fun i=>Classical.choose_spec (hSmall i)
 let E:=fun i=>Capped A (u i) (b i)
 have hEv:∀i,M.valid (E i):=fun i=>M.cap_valid A hAv (u i) (b i)
 have hSub:∀i x,E i x→Wet M A t x∧D i x:=by
   intro i x hx
   constructor
   · exact ⟨u i,b i,hx,by have h:=(hb i).2;grind⟩
   · exact hOrig i x ⟨hx.1,Std.le_trans hx.2 (hb i).1⟩
 have hLower:∀i,t*(2:K)⁻¹≤vol P (E i):=by
   intro i;rw[(hAgree _ (hEv i) (fun _ hx=>hx.1)).2];exact Std.le_of_eq (by have h:=(hb i).2;grind)
 have hWsub:∀x,Wet M A t x→A x:=by intro x hx;obtain ⟨u,a,hx,_⟩:=hx;exact hx.1
 have h:=wet_scale_count P (Wet M A t) D E (hAgree _ hWet hWsub).1 (fun i=>(hAgree _ (hD i) (hDsub i)).1) (fun i=>(hAgree _ (hEv i) (fun _ hx=>hx.1)).1) hSub t s B ht hs hB hLower hL2
 rw[(hAgree _ hWet hWsub).2] at h
 exact h
end R141PaddedCapFamilies
#print axioms R141PaddedCapFamilies.padded_family_valid

#print axioms R141PaddedCapFamilies.actual_family_lower_count

#print axioms R141PaddedCapFamilies.actual_wet_scale_count_local

