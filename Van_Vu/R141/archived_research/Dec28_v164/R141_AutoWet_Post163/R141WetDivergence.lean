import R141WetDyadicBands
namespace R141WetDivergence
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry R141WidthGrouping R141ActualWeightedStep R141ActualCapFamilies R141ActualWeightedGeometry R141CapBoundaryAgreement R141GeneralWeightedStep R141ActualIntervalBase R141IntervalBase R141WeightedRecursive R141CutoffMoments R141ActualCapMetadataV2 R141ActualFamilyMoments R141RobustHullCells R141CutoffSliceBoundedness R141ActiveCapNormalization R141ElementaryWetDivergence R141CapCutVolume R141WetSliceLower R141WetDyadicBands
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def wetLowerConst (d:Nat):K:=(4*power (2:K) d*power (2:K) d*capSymConstant (d+1))⁻¹
theorem wet_lower_const_pos (d:Nat):0<wetLowerConst (K:=K) d:=by
 unfold wetLowerConst
 have h:=power_positive (2:K) (by grind) d
 exact Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) h) h) (cap_sym_constant_pos (d+1)))
theorem actual_wet_ratio_lower (sup:SupExists (K:=K)){A:Type}{d:Nat}(hd:0<d)
 (M:AffineVolumeModel d K)(N:AffineVolumeModel (d+1) K)(L:LinearVolume N)(F:HorizontalVolume M N)(U:HorizontalUpperVolume M N)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hAv:N.valid (Body normal off))
 (R C:K)(hR:0<R)(hC:0≤C)(hBox:Box R (Body normal off))(hVol:N.vol (Body normal off)=1)
 (Fslice:SliceVolumeModel d K R C)(MFslice:SliceAgreement M R C Fslice)
 (hFlat:∀B,N.valid B→(∃a,∀x,B x→x 0=a)→N.vol B=0)
 (hSym:∀s,N.valid (symmetrySmall N (Body normal off) s))
 (hSliceSym:∀z s,M.valid (symmetrySmall M (Section (Body normal off) z) s))
 (hTrim:∀s,0<s→∃B,N.valid B∧N.vol B=N.vol (symmetrySmall N (Body normal off) s)∧∀x,B x→symmetrySmall N (Body normal off) s x∧0<symmetricVolumeAt N (Body normal off) x)
 (hPolar:∀x,Body normal off x→0<symmetricVolumeAt N (Body normal off) x→Nonempty (PolarBodyData N normal (shiftOffsets normal off x)))
 (t VN:K)(ht:0<t)(J:Nat)(htSmall:t≤capSymConstant (d+1)*((2:K)⁻¹*power (4:K)⁻¹ ((d+1)*J)))
 (hWet:N.valid (Wet N (Body normal off) t))(hVN:t*VN=N.vol (Wet N (Body normal off) t)):
 (J:K)*wetLowerConst d≤VN:=by
 let c:K:=capSymConstant (d+1)
 let s:=t*c⁻¹
 have hc:0<c:=cap_sym_constant_pos (d+1)
 have hcN:c≠0:=by grind
 have hs:0<s:=OrderedRing.mul_pos ht (Field.IsOrdered.inv_pos_iff.mpr hc)
 have hst:c*s=t:=by unfold s;have h:=Field.mul_inv_cancel hcN;grind
 have hSmall:s≤(2:K)⁻¹*power (4:K)⁻¹ ((d+1)*J):=by
   have H:=OrderedRing.mul_le_mul_of_nonneg_right htSmall (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hc))
   change s≤c*((2:K)⁻¹*power (4:K)⁻¹ ((d+1)*J))*c⁻¹ at H
   have he:c*((2:K)⁻¹*power (4:K)⁻¹ ((d+1)*J))*c⁻¹=(2:K)⁻¹*power (4:K)⁻¹ ((d+1)*J):=by have h:=Field.mul_inv_cancel hcN;grind
   rwa[he] at H
 have H0:=actual_symmetry_dyadic_lower sup hd M N F U normal off hAv R C hR hC hBox hVol Fslice MFslice hFlat s hs J hSmall (hSym s) hSliceSym
 obtain ⟨B,hB,hBE,hSub⟩:=hTrim s hs
 have hin:∀x,B x→Wet N (Body normal off) t x:=by
   intro x hx
   obtain ⟨hX,hp⟩:=hSub x hx
   obtain ⟨u,hu⟩:=actual_cap_from_symmetry sup N L normal off hAv R hR hBox x hX.1 (Classical.choice (hPolar x hX.1 hp))
   have H:=OrderedRing.mul_le_mul_of_nonneg_left hX.2 (Std.le_of_lt hc)
   change c*symmetricVolumeAt N (Body normal off) x≤c*s at H
   rw[hst] at H
   exact ⟨u,dot u x,⟨hX.1,Std.le_refl _⟩,Std.le_trans hu H⟩
 have H1:=N.mono B _ hB hWet hin
 rw[hBE,←hVN] at H1
 have H2:=Std.le_trans H0 H1
 have hE:(J:K)*s*(4*power (2:K) d*power (2:K) d)⁻¹=t*((J:K)*wetLowerConst d):=by
   unfold wetLowerConst s
   change (J:K)*(t*c⁻¹)*(4*power (2:K) d*power (2:K) d)⁻¹=t*((J:K)*(4*power (2:K) d*power (2:K) d*c)⁻¹)
   rw[Field.inv_mul]
   grind
 rw[hE] at H2
 have hi:=Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt ht)
 have H3:=OrderedRing.mul_le_mul_of_nonneg_left H2 hi
 have hn:t≠0:=by grind
 rw[←Semiring.mul_assoc,Field.inv_mul_cancel hn,Semiring.one_mul,←Semiring.mul_assoc,Field.inv_mul_cancel hn,Semiring.one_mul] at H3
 exact H3
theorem wet_ratio_sample_threshold (sup:SupExists (K:=K))(d:Nat)(V0:K):
 ∃J n0:Nat,V0≤(J:K)*wetLowerConst d∧∀n:Nat,n0≤n→∀t:K,0<t→(n:K)*t=1→
 t≤capSymConstant (d+1)*((2:K)⁻¹*power (4:K)⁻¹ ((d+1)*J)):=by
 let c:=wetLowerConst (K:=K) d
 have hc:0<c:=wet_lower_const_pos d
 have hcn:c≠0:=by grind
 obtain ⟨J,hJ⟩:=arch_from_sup sup (V0*c⁻¹)
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt hJ) (Std.le_of_lt hc)
 have he:V0*c⁻¹*c=V0:=by have h:=Field.mul_inv_cancel hcn;grind
 rw[he] at hM
 let τ:=capSymConstant (K:=K) (d+1)*((2:K)⁻¹*power (4:K)⁻¹ ((d+1)*J))
 have hτ:0<τ:=OrderedRing.mul_pos (cap_sym_constant_pos (d+1)) (OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr (by grind)) (power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _))
 obtain ⟨n0,hn0⟩:=arch_from_sup sup τ⁻¹
 refine ⟨J,n0,hM,?_⟩
 intro n hn t ht hnt
 have hn':(n0:K)≤(n:K):=nat_le hn
 have hL:τ⁻¹≤(n:K):=Std.le_trans (Std.le_of_lt hn0) hn'
 have h:=OrderedRing.mul_le_mul_of_nonneg_right hL (Std.le_of_lt ht)
 rw[hnt] at h
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt hτ)
 have hτN:τ≠0:=by grind
 have hE:τ*(τ⁻¹*t)=t:=by have h:=Field.mul_inv_cancel hτN;grind
 rw[hE,Semiring.mul_one] at h2
 exact h2
end R141WetDivergence
#print axioms R141WetDivergence.actual_wet_ratio_lower
#print axioms R141WetDivergence.wet_ratio_sample_threshold
