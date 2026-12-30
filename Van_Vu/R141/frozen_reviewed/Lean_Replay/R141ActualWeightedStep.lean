import R141WidthAbsorptionActive
import R141SectionAreaBound
namespace R141ActualWeightedStep
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141WidthAbsorptionActive R141SectionAreaBound
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def actualWeight {d:Nat}(sup:SupExists (K:=K))(N:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(s:K)(x:V (K:=K) d):K:=
 posRoot sup (denom d) (safeRatio s (symmetricVolumeAt N A) x)
structure ActualClassMeasure {A:Type}{d:Nat}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)
 (N:AffineVolumeModel (d+1) K)(normal:A→V (K:=K) (d+1))(off:A→K)
 (P:Volume (V (K:=K) (d+1)) K)(Q:Volume K K)(R:K→Volume (V (K:=K) d) K)(s W:K) where
 full_valid:∀m (u:Fin m→V (K:=K) (d+1))(b:Fin m→K)(low high:Fin m→V (K:=K) (d+1)),
   P.valid (tagTotal (K:=K) (actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high))
 class_valid:∀m (u:Fin m→V (K:=K) (d+1))(b:Fin m→K)(low high:Fin m→V (K:=K) (d+1)) i j,
   P.valid (tagClass (K:=K) (actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high)
    (actualFirst sup low high W) (actualSecond sup M (fun l=>Capped (Body normal off) (u l) (b l)) W s) i j)
 selected_valid:∀m (u:Fin m→V (K:=K) (d+1))(b:Fin m→K)(low high:Fin m→V (K:=K) (d+1)) i j l,
   Q.valid (indicator (actualSelected sup M (fun l=>Capped (Body normal off) (u l) (b l)) low high W s i j l))
 fubini:∀m (u:Fin m→V (K:=K) (d+1))(b:Fin m→K)(low high:Fin m→V (K:=K) (d+1)) i j,
   let F:=tagClass (K:=K) (actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high) (actualFirst sup low high W) (actualSecond sup M (fun l=>Capped (Body normal off) (u l) (b l)) W s) i j
   FiberIntegral P Q R (fun x=>power (actualWeight sup N (Body normal off) s x) 2*(F x*F x))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem power_two_same (x:K):power x 2=x*x:=by simp only[power];grind
theorem width_cap_area {d:Nat}(M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(V0:HorizontalVolume M N)
 (B:V (K:=K) (d+1)→Prop)(hB:N.valid B)(hC:Convex B)(low high:V (K:=K) (d+1))(hLow:B low)(hHigh:B high)
 (W s hi:K)(hW:0<W)(hs:0<s)(_hhi:0<hi)
 (hWidth:power (2:K)⁻¹ (denom (d+1))*W<high 0-low 0)
 (hCap:N.vol B≤hi*s)(hSmall:hi≤power (2:K)⁻¹ d*power (2:K)⁻¹ (denom (d+1))/4):
 ∀z,M.vol (Section B z)≤s*W⁻¹:=by
 intro z
 let r:=power (2:K)⁻¹ (denom (d+1))
 have hr:0<r:=power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _
 have hrW:0<r*W:=OrderedRing.mul_pos hr hW
 have hsR:0<r*s:=OrderedRing.mul_pos hr hs
 have H:=OrderedRing.mul_le_mul_of_nonneg_right hSmall (show 0≤s by grind)
 have hV:N.vol B≤power (2:K)⁻¹ d*(r*s/4):=Std.le_trans hCap (by unfold r;grind)
 have h:=cap_width_section_bound M N V0 B hB hC z low high hLow hHigh (r*W) hrW (Std.le_of_lt hWidth) (r*s) hV
 have e:r*s*(r*W)⁻¹=s*W⁻¹:=by
   have hR:r≠0:=by grind
   have hW0:W≠0:=by grind
   rw[Field.inv_mul]
   grind
 rwa[e] at h
theorem polar_multiplicity_constant_pos (d:Nat)(lo hi:K)(hlo:0<lo)(hhi:0<hi):0<polarMultiplicityConstant d lo hi:=by
 unfold polarMultiplicityConstant
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 let h:=power (4:K) d*hi
 let b0:=lo*(power r d)⁻¹
 let u0:=power (2*r) d*h
 have hr:0<r:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ (by grind) _))
 have hh:0<h:=OrderedRing.mul_pos (R141PoissonAnalytic.power_positive _ (by grind) _) hhi
 have hb:0<b0:=OrderedRing.mul_pos hlo (Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ hr _))
 have hu:0<u0:=OrderedRing.mul_pos (R141PoissonAnalytic.power_positive _ (OrderedRing.mul_pos (by grind) hr) _) hh
 have hC:=constants_positive (K:=K) d
 have hP:0<power ((h*lo⁻¹)*u0) d:=R141PoissonAnalytic.power_positive _ (OrderedRing.mul_pos (OrderedRing.mul_pos hh (Field.IsOrdered.inv_pos_iff.mpr hlo)) hu) _
 have he:0<power (eConstant d) d*b0:=OrderedRing.mul_pos (R141PoissonAnalytic.power_positive _ hC.2.1 _) hb
 exact (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hP hC.1) hC.2.2.2) (R141PoissonAnalytic.power_positive _ hC.2.2.1 _)) (Field.IsOrdered.inv_pos_iff.mpr he))
noncomputable def groupRangeConstant (d:Nat)(hi:K):K:=2*widthConstant d hi*(power (2:K)⁻¹ (denom d))⁻¹
theorem group_range_constant_pos (d:Nat)(hi:K)(hhi:0<hi):0<groupRangeConstant d hi:=
 OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (width_constant_pos d hi hhi)) (Field.IsOrdered.inv_pos_iff.mpr (power_positive _ (by grind) _))
set_option maxHeartbeats 4000000 in
theorem actual_weighted_step (sup:SupExists (K:=K)){A:Type}{d m:Nat}
 (M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(L:LinearVolume N)(V0:HorizontalVolume M N)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (P:Volume (V (K:=K) (d+1)) K)(MC:MonotoneVolume P)(Q:Volume K K)(VV:VerticalVolume Q)(R:K→Volume (V (K:=K) d) K)
 (u p:Fin m→V (K:=K) (d+1))(b:Fin m→K)(part:Fin m→V (K:=K) (d+1)→Prop)
 (hu:∀i,∃j,u i j≠0)(hp:∀i,Body normal off (p i))(hMin:∀i x,Body normal off x→dot (u i) (p i)≤dot (u i) x)
 (hPart:∀i,N.valid (part i))(hSub:∀i x,part i x→Capped (Body normal off) (u i) (b i) x)
 (hDis:∀i j x,i≠j→part i x→¬part j x)
 (s W lo hi C:K)(hs:0<s)(hW:0<W)(hlo:0<lo)(hhi:0<hi)(hC:0≤C)
 (hSmall:hi≤power (2:K)⁻¹ d*power (2:K)⁻¹ (denom (d+1))/4)
 (hPvol:∀i,lo*s≤N.vol (part i))(hCvol:∀i,N.vol (Capped (Body normal off) (u i) (b i))≤hi*s)
 (low high:Fin m→V (K:=K) (d+1))(hLow:∀l,Capped (Body normal off) (u l) (b l) (low l))(hHigh:∀l,Capped (Body normal off) (u l) (b l) (high l))
 (hLower:∀l x,Capped (Body normal off) (u l) (b l) x→low l 0≤x 0)
 (hUpper:∀l x,Capped (Body normal off) (u l) (b l) x→x 0≤high l 0)
 (hWidth:∀l,0<high l 0-low l 0∧high l 0-low l 0≤W)
 (models:∀a:K,0<a→SliceModelFamily sup M N normal off R s a C)
 (measures:∀a:K,0<a→ActualClassMeasure sup M N normal off P Q R s a)
 (hw:P.valid (actualWeight sup N (Body normal off) s))
 (hActiveAmbient:∀x l,actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high x l→0<symmetricVolumeAt N (Body normal off) x):
 energy P (actualWeight sup N (Body normal off) s)
   (tagTotal (K:=K) (actualActive M (fun l=>Capped (Body normal off) (u l) (b l)) (Body normal off) low high))≤
 160*posRoot sup (denom (d+1)) (groupRangeConstant (d+1) hi)*
 classConstant sup (d+1) (liftConstant (K:=K) d) (classPolarBoundConstant d lo hi) C (power (97:K) d)*(m:K)*s:=by
 classical
 let A0:=Body normal off
 let B:=fun l=>Capped A0 (u l) (b l)
 let D:=actualActive M B A0 low high
 let ratio:=safeRatio s (symmetricVolumeAt N A0)
 let w:=actualWeight sup N A0 s
 let q:=denom (d+1)
 let r:=power (2:K)⁻¹ q
 let v:=fun l=>high l 0-low l 0
 have hr:0<r:=power_positive _ (by grind) _
 have hBin:∀l,∃i:Nat,r*widthScale W q i<v l∧v l≤widthScale W q i:=fun l=>width_dyadic_bin sup q (denom_pos _) W _ hW (hWidth l).1 (hWidth l).2
 let tag:=fun l=>Classical.choose (hBin l)
 have ht:∀l,r*widthScale W q (tag l)<v l∧v l≤widthScale W q (tag l):=fun l=>Classical.choose_spec (hBin l)
 obtain ⟨g,hg⟩:=finite_tag_bound tag
 let mG:=fun i:Fin g=>(groupList tag i.val).length
 let f:=fun (i:Fin g)(j:Fin (mG i))=>(groupList tag i.val).get j
 let WG:=fun i:Fin g=>widthScale W q i.val
 have hWG:∀i,0<WG i:=fun i=>OrderedRing.mul_pos hW (power_positive _ (by grind) _)
 have hTag:∀i j,tag (f i j)=i.val:=fun i j=>group_get_tag tag i.val j
 have hInj:∀i a b,f i a=f i b→a=b:=fun i a b=>group_get_injective tag i.val a b
 let F:=fun i:Fin g=>tagTotal (K:=K) (fun x (j:Fin (mG i))=>D x (f i j))
 let Act:=fun x (i:Fin g)=>∃j:Fin (mG i),D x (f i j)
 have hF:∀i,P.valid (F i):=fun i=>(measures (WG i) (hWG i)).full_valid (mG i) (fun j=>u (f i j)) (fun j=>b (f i j)) (fun j=>low (f i j)) (fun j=>high (f i j))
 have hTotal:tagTotal (K:=K) D=(fun x=>sumV (fun i=>F i x)):=by
   funext x
   exact (grouped_count_sum tag hg (fun l y=>D y l) x).symm
 have hMass:sumV (fun i:Fin g=>(mG i:K))=(m:K):=grouped_mass_sum tag hg
 have hZero:∀x i,¬Act x i→F i x=0:=by
   intro x i h
   exact count_zero (fun (j:Fin (mG i)) y=>D y (f i j)) x (fun j hj=>h ⟨j,hj⟩)
 have hFamily:∀i,Nonempty (WidthFamilyCertificate sup P (fun x=>power (w x) 2) (F i) (fun j=>low (f i j) 0) (fun j=>high (f i j) 0)
   (WG i) s (d+1) (liftConstant (K:=K) d) (classPolarBoundConstant d lo hi) C (power (97:K) d)):=by
   intro i
   have hWi:=hWG i
   let model:=models (WG i) hWi
   let ms:=measures (WG i) hWi
   have hBins:∀j:Fin (mG i),r*WG i<v (f i j)∧v (f i j)≤WG i:=by
     intro j
     have h:=ht (f i j)
     rw[hTag i j] at h
     exact h
   have hArea:∀j z,M.vol (Section (B (f i j)) z)≤s*(WG i)⁻¹:=by
     intro j
     exact width_cap_area M N V0 (B (f i j)) (N.cap_valid _ hAv _ _) (convex_cap _ (body_convex _ _) _ _)
       (low (f i j)) (high (f i j)) (hLow _) (hHigh _) (WG i) s hi hWi hs hhi (hBins j).1 (hCvol _) hSmall
   exact actual_width_family_certificate sup M N L V0 normal off hAv P MC Q VV R (fun j=>u (f i j)) (fun j=>p (f i j)) (fun j=>b (f i j)) (fun j=>part (f i j))
      (fun j=>hu _) (fun j=>hp _) (fun j x=>hMin _ x) (fun j=>hPart _) (fun j x=>hSub _ x)
      (fun a b x hab=>hDis _ _ x (fun he=>hab (hInj i a b he))) s (WG i) lo hi C hs hWi hlo hhi
      (fun j=>hPvol _) (fun j=>hCvol _) (fun j=>low (f i j)) (fun j=>high (f i j)) (fun j=>hLow _) (fun j=>hHigh _)
      (fun j=>(hBins j).2) hArea model (ms.full_valid _ _ _ _ _) (ms.class_valid _ _ _ _ _) (ms.selected_valid _ _ _ _ _) (ms.fubini _ _ _ _ _)
 let Cw:=widthConstant (d+1) hi
 have hCw:0<Cw:=width_constant_pos _ _ hhi
 have hRpos:∀x,0<ratio x:=safe_ratio_pos s hs _
 have hWpos:∀x,0<w x:=fun x=>(root_spec sup _ (denom_pos _) _ (hRpos x)).1
 have hGeom:∀x,(∃i,Act x i)→∃Lx:K,0<Lx∧∀i,Act x i→Lx≤2*WG i∧WG i≤Cw*r⁻¹*ratio x*Lx:=by
   intro x hx
   obtain ⟨i,j,hj⟩:=hx
   have hA:A0 x:=hj.2.2.2.1.1
   have hP:=hActiveAmbient x (f i j) hj
   let data:=Classical.choice ((models W hW).polar x hA hP)
   let DS:=width_data_from_max (SymRegion (Body normal (shiftOffsets normal off x))) data.sym.maxima (unitV 0)
   let Lx:=width DS
   have hLx:0<Lx:=actual_symmetric_width_positive N _ data.sym DS
   refine ⟨Lx,hLx,?_⟩
   intro k hk
   obtain ⟨t,htA⟩:=hk
   let l:=f k t
   have hh:=actual_active_width_compare sup N normal off hAv x hA data (u l) (p l) (b l) (hp l) (hMin l) htA.2.2.2.1
      (low l) (high l) (hLow l) (hHigh l) (hLower l) (hUpper l) s hi hs hhi (hCvol l)
   dsimp only at hh
   have hB:=ht l
   have hT:tag l=k.val:=hTag k t
   rw[hT] at hB
   change r*WG k<v l∧v l≤WG k at hB
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hB.2 (show 0≤(2:K) by grind)
   have h2:=OrderedRing.mul_lt_mul_of_pos_right hB.1 (Field.IsOrdered.inv_pos_iff.mpr hr)
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right hh.2.2 (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hr))
   have hL:Lx≤2*v l:=hh.2.1
   have hrn:r≠0:=by grind
   have hEq:r*WG k*r⁻¹=WG k:=by grind
   rw[hEq] at h2
   have hEq2:(widthConstant (d+1) hi*ratio x*Lx)*r⁻¹=Cw*r⁻¹*ratio x*Lx:=by unfold Cw;grind
   change v l*r⁻¹≤(widthConstant (d+1) hi*ratio x*Lx)*r⁻¹ at h3
   rw[hEq2] at h3
   exact ⟨Std.le_trans hL h1,Std.le_trans (Std.le_of_lt h2) h3⟩
 let Z:=fun x=>if h:∃i,Act x i then Classical.choose (hGeom x h) else 1
 have hZ:∀x,0<Z x:=by
   intro x;unfold Z;split
   · next h=>exact (Classical.choose_spec (hGeom x h)).1
   · grind
 have hZbounds:∀x i,Act x i→Z x≤2*WG i∧WG i≤Cw*r⁻¹*ratio x*Z x:=by
   intro x i hi
   have h:∃i,Act x i:=⟨i,hi⟩
   unfold Z;rw[dif_pos h]
   exact (Classical.choose_spec (hGeom x h)).2 i hi
 let lowW:=fun x=>Z x/2
 let highW:=fun x=>if ∃i,Act x i then Cw*r⁻¹*ratio x*Z x else lowW x
 have hloW:∀x,0<lowW x:=by intro x;unfold lowW;have h:=hZ x;grind
 have hRange:∀x i,Act x i→lowW x≤WG i∧WG i≤highW x:=by
   intro x i hi
   have h:=hZbounds x i hi
   unfold highW;rw[if_pos ⟨i,hi⟩]
   exact ⟨by unfold lowW;grind,h.2⟩
 have hLH:∀x,lowW x≤highW x:=by
   intro x
   by_cases h:∃i,Act x i
   · obtain ⟨i,hi⟩:=h
     exact Std.le_trans (hRange x i hi).1 (hRange x i hi).2
   · unfold highW;rw[if_neg h];exact Std.le_refl _
 have hRat:∀x,(∃i,Act x i)→highW x*(lowW x)⁻¹≤groupRangeConstant (d+1) hi*ratio x:=by
   intro x h
   unfold highW lowW groupRangeConstant
   rw[if_pos h]
   have hZne:Z x≠0:=by have h:=hZ x;grind
   have e:(Z x/2)⁻¹=2*(Z x)⁻¹:=by grind
   rw[e]
   have hE:Cw*r⁻¹*ratio x*Z x*(2*(Z x)⁻¹)=2*Cw*r⁻¹*ratio x:=by grind
   rw[hE]
   change 2*Cw*r⁻¹*ratio x≤2*Cw*r⁻¹*ratio x
   exact Std.le_refl _
 let G:=liftConstant (K:=K) d
 let H:=classPolarBoundConstant d lo hi
 let J:=power (97:K) d
 let Bc:=classConstant sup (d+1) G H C J
 have hG:0<G:=(lift_constants_positive (K:=K) d).2.2
 have hH:0<H:=by
   unfold H classPolarBoundConstant
   have hT:0<classTestMassConstant (K:=K) d:=class_test_constant_pos d
   have hV:0<liftConstant (K:=K) d*(classTestMassConstant (K:=K) d)⁻¹*(classTestMassConstant (K:=K) d)⁻¹:=OrderedRing.mul_pos (OrderedRing.mul_pos hG (Field.IsOrdered.inv_pos_iff.mpr hT)) (Field.IsOrdered.inv_pos_iff.mpr hT)
   -- strict positivity of the polar constant is elementary
   have hPpos:=polar_multiplicity_constant_pos (d+1) lo hi hlo hhi
   exact OrderedRing.mul_pos hPpos (power_positive _ hV _)
 have hJ:0≤J:=Std.le_of_lt (power_positive _ (by grind) _)
 have hw2:P.valid (fun x=>power (w x) 2):=by
   have e:(fun x=>power (w x) 2)=(fun x=>w x*w x):=by funext x;exact power_two_same _
   rw[e];exact P.mul _ _ hw hw
 have hw20:∀x,0≤power (w x) 2:=fun x=>Std.le_of_lt (power_positive _ (hWpos x) _)
 let BB:=fun i:Fin g=>32*Bc*(mG i:K)*s
 have hGroup:∀i,energy P (fun x=>w x*w x) (F i)≤BB i:=by
   intro i
   have h:=width_family_certificate_bound sup P (fun x=>power (w x) 2) (F i) hw2 hw20 (fun j=>low (f i j) 0) (fun j=>high (f i j) 0)
     (WG i) s (hWG i) hs (d+1) (by omega) G H C J hG hH hC hJ (Classical.choice (hFamily i))
   have e:(fun x=>power (w x) 2)=(fun x=>w x*w x):=by funext x;exact power_two_same _
   rwa[e] at h
 have h:=width_group_root_absorption_active sup P (d+1) ratio w hRpos (fun _=>rfl) hw F hF Act hZero W (groupRangeConstant (d+1) hi)
   hW (group_range_constant_pos _ _ hhi) lowW highW hloW hLH hRange hRat BB hGroup
 rw[←hTotal] at h
 have hE:BB=(fun i:Fin g=>(32*Bc*s)*(mG i:K)):=by funext i;unfold BB;grind
 rw[hE,sumV_scale,hMass] at h
 change energy P w (tagTotal D)≤160*posRoot sup (denom (d+1)) (groupRangeConstant (d+1) hi)*Bc*(m:K)*s
 grind
end R141ActualWeightedStep
#print axioms R141ActualWeightedStep.actual_weighted_step

