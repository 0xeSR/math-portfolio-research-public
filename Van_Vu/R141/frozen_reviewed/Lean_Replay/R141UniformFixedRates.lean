import R141FixedRateConstants
import R141UniformWetUpper
namespace R141UniformFixedRates
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141PositiveRoots R141ActualHullNormal R141UniformRateAlgebra R141StandardizedHullLimit R141FixedRateConstants R141RationalMoments R141RealExponential R141MarkedOccupancy R141WetUpper R141PolarGeometry R141CentroidOutline R141HullContinuity R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem power_four (x:K):power x 4=x*x*x*x:=by simp only[power];grind
theorem geometric_tail_polynomial (n:Nat)(hn:32≤n):
 power (4*(5:K)⁻¹) (n/2)≤power (64*(n:K)⁻¹) 4:=by
 let j:=n/8
 have hj:0<j:=by unfold j;omega
 have hJ:0<(j:K):=by
   obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (by omega: j≠0)
   rw[hk];exact cast_succ_positive _
 have hn0:0<(n:K):=by cases n with |zero=>omega |succ n=>exact cast_succ_positive _
 have hJ2:4*j≤n/2:=by unfold j;omega
 have hJ3:n≤16*j:=by unfold j;omega
 let r:K:=4*(5:K)⁻¹
 have hr:0<r:=by unfold r;grind
 have hr1:r≤1:=by unfold r;grind
 have hInv:r⁻¹=(5:K)/4:=by unfold r;grind
 have hP:=bernoulli_power_lower r⁻¹ (by rw[hInv];grind) j
 rw[hInv] at hP
 have hpow:power r⁻¹ j=(power r j)⁻¹:=power_inverse r (by grind) j
 have he:power ((5:K)/4) j=(power r j)⁻¹:=by rw[←hInv];exact hpow
 rw[he] at hP
 have hJ4:((j:K)/4)≤(power r j)⁻¹:=by grind
 have hJ4p:0<(j:K)/4:=by have h:=OrderedRing.mul_pos hJ (Field.IsOrdered.inv_pos_iff.mpr (show (0:K)<4 by grind));grind
 have hJ5:=inverse_order ((j:K)/4) ((power r j)⁻¹) hJ4p hJ4
 have hJ6:power r j≤4*(j:K)⁻¹:=by
   rw[Field.inv_inv,Field.div_eq_mul_inv,Field.inv_mul,Field.inv_inv] at hJ5
   exact Std.le_trans hJ5 (by grind)
 have hC:n≤16*j:=hJ3
 have hCast:=nat_le (K:=K) hC
 have hCast':(n:K)≤16*(j:K):=by grind
 have hJr:=inverse_order (n:K) (16*(j:K)) hn0 hCast'
 have hB:=OrderedRing.mul_le_mul_of_nonneg_left hJr (show (0:K)≤64 by grind)
 have hH:4*(j:K)⁻¹≤64*(n:K)⁻¹:=by
   rw[Field.inv_mul] at hB
   have he:(64:K)*(16⁻¹*(j:K)⁻¹)=4*(j:K)⁻¹:=by grind
   rwa[he] at hB
 have hMon:=power_index_antitone r hr hr1 (j*4) (n/2) (by omega)
 rw[←power_iterate] at hMon
 exact Std.le_trans hMon (power_monotone _ _ (Std.le_of_lt (R141PoissonAnalytic.power_positive r hr j)) (Std.le_trans hJ6 hH) 4)
theorem fixed_error_normalized (sup:SupExists (K:=K))(n:Nat)(hn:32≤n)(t VN A B:K)(ht:0<t)(hLT:(n:K)*t=1)(hVN:1≤VN):
 let D:=A*A*t*t*t*VN
 let E:=(B*t*t*VN)*(B*t*t*VN)
 fixedErrorSq sup n D E≤t*t*VN*(A*A*(posRoot sup 2 (n:K))⁻¹+B*B*t*VN+2*power (64:K) 4*t*t):=by
 dsimp
 let D:=A*A*t*t*t*VN
 let E:=(B*t*t*VN)*(B*t*t*VN)
 let x:=posRoot sup 2 (n:K)
 have hn0:0<(n:K):=by cases n with |zero=>omega |succ n=>exact cast_succ_positive _
 have hx:0<x:=(positive_root_square_eq sup _ hn0).1
 have hx2:x*x=(n:K):=(positive_root_square_eq sup _ hn0).2
 have htx:t*x=x⁻¹:=by
   have h:t*(x*x)=1:=by rw[hx2];grind
   have hI:x*x⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind
 have hD:D*x=t*t*VN*(A*A*x⁻¹):=by
   calc
     _=t*t*VN*(A*A*(t*x)):=by unfold D;grind
     _=_:=by rw[htx]
 have hE:E*(n:K)=t*t*VN*(B*B*t*VN):=by unfold E;grind
 have hInv:(n:K)⁻¹=t:=by grind
 have htPoly:=geometric_tail_polynomial (K:=K) n hn
 rw[hInv,power_product (64:K) t 4,power_four t] at htPoly
 have htB:=OrderedRing.mul_le_mul_of_nonneg_left htPoly (show (0:K)≤2 by grind)
 have hV:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤2*power (64:K) 4 by have h:=R141PoissonAnalytic.power_positive (64:K) (by grind) 4;grind) (Std.le_of_lt ht)) (Std.le_of_lt ht)
 have hV4:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hV (Std.le_of_lt ht)) (Std.le_of_lt ht)
 have hGrow:=OrderedRing.mul_le_mul_of_nonneg_right hVN hV4
 unfold fixedErrorSq
 change D*x+E*(n:K)+2*power (4*(5:K)⁻¹) (n/2)≤_
 rw[hD,hE]
 grind
noncomputable def normalizedErrorBound (sup:SupExists (K:=K))(n:Nat)(t VN A B:K):K:=
 A*A*(posRoot sup 2 (n:K))⁻¹+B*B*t*VN+2*power (64:K) 4*t*t
theorem normalized_error_nonneg (sup:SupExists (K:=K))(n:Nat)(hn:32≤n)(t VN A B:K)(ht:0<t)(hVN:1≤VN):0≤normalizedErrorBound sup n t VN A B:=by
 have hn0:0<(n:K):=by cases n with |zero=>omega |succ n=>exact cast_succ_positive _
 have hr:0<posRoot sup 2 (n:K):=(positive_root_square_eq sup _ hn0).1
 have h1:=OrderedRing.mul_nonneg (sq_nonneg A) (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hr))
 have h2:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (sq_nonneg B) (Std.le_of_lt ht)) (show 0≤VN by grind)
 have h3:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤(2:K) by grind) (Std.le_of_lt (R141PoissonAnalytic.power_positive _ (show (0:K)<64 by grind) 4))) (Std.le_of_lt ht)) (Std.le_of_lt ht)
 unfold normalizedErrorBound sq at *
 grind
theorem normalized_error_threshold (sup:SupExists (K:=K))(n:Nat)(hn:32≤n)(t VN A B α:K)(ht:0<t)(hLT:(n:K)*t=1)(hVN:1≤VN)(hα:0<α)
 (hE:4*normalizedErrorBound sup n t VN A B≤α*α):
 let D:=A*A*t*t*t*VN
 let E:=(B*t*t*VN)*(B*t*t*VN)
 4*fixedErrorSq sup n D E≤α*α*t*t*VN∧
 2*posRoot sup 2 (fixedErrorSq sup n D E)*(α*t*posRoot sup 2 VN)⁻¹≤2*posRoot sup 2 (normalizedErrorBound sup n t VN A B)*α⁻¹:=by
 dsimp
 let D:=A*A*t*t*t*VN
 let E:=(B*t*t*VN)*(B*t*t*VN)
 let H:=normalizedErrorBound sup n t VN A B
 let δ:=posRoot sup 2 (fixedErrorSq sup n D E)
 let r:=posRoot sup 2 VN
 let s:=posRoot sup 2 H
 have hH0:0≤H:=normalized_error_nonneg sup n hn t VN A B ht hVN
 have hF:=fixed_error_normalized sup n hn t VN A B ht hLT hVN
 change fixedErrorSq sup n D E≤t*t*VN*H at hF
 have hD:0≤D:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (sq_nonneg A) (Std.le_of_lt ht)) (Std.le_of_lt ht)) (Std.le_of_lt ht)) (by grind)
 have hE0:0≤E:=sq_nonneg _
 obtain ⟨hδ,hδ2⟩:=root_two_square sup _ (fixedErrorSq_nonneg sup n D E hD hE0)
 obtain ⟨hs,hs2⟩:=root_two_square sup H hH0
 obtain ⟨hr,hr2⟩:=positive_root_square_eq sup VN (by grind)
 have hδB:δ≤t*r*s:=by
   apply nonneg_root_le _ _ hδ (OrderedRing.mul_nonneg (Std.le_of_lt (OrderedRing.mul_pos ht hr)) hs)
   have h1:(t*r*s)*(t*r*s)=t*t*(r*r)*(s*s):=by grind
   change δ*δ≤_
   rw[hδ2,h1,hr2,hs2]
   exact hF
 have hP:0≤t*t*VN:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Std.le_of_lt ht) (Std.le_of_lt ht)) (by grind)
 have hS:=OrderedRing.mul_le_mul_of_nonneg_left hF (show 0≤(4:K) by grind)
 have hSS:=OrderedRing.mul_le_mul_of_nonneg_right hE hP
 have hI:0<(α*t*r)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos (OrderedRing.mul_pos hα ht) hr)
 have hB:=OrderedRing.mul_le_mul_of_nonneg_right hδB (Std.le_of_lt hI)
 have hB2:=OrderedRing.mul_le_mul_of_nonneg_left hB (show 0≤(2:K) by grind)
 have hIdentity:t*r*s*(α*t*r)⁻¹=s*α⁻¹:=by
   rw[Field.inv_mul,Field.inv_mul]
   grind
 rw[hIdentity] at hB2
 refine ⟨?_,?_⟩
 · change 4*H≤α*α at hE
   grind
 · change 2*δ*(α*t*r)⁻¹≤2*s*α⁻¹
   grind
noncomputable def wetUpperConstant (sup:SupExists (K:=K))(d:Nat):K:=
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 posRoot sup d (4*(1+power (d:K) d)*power r d)
theorem wet_upper_constant_pos (sup:SupExists (K:=K))(d:Nat)(hd:0<d):0<wetUpperConstant sup d:=by
 unfold wetUpperConstant
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 have hr:0<r:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _))
 have hd0:0<(d:K):=by cases d with |zero=>omega |succ d=>exact cast_succ_positive _
 have hc:=OrderedRing.mul_pos (show (0:K)<4 by grind) (show 0<1+power (d:K) d by have h:=R141PoissonAnalytic.power_positive _ hd0 d;grind)
 exact (root_spec sup d hd _ (OrderedRing.mul_pos hc (R141PoissonAnalytic.power_positive _ hr d))).1
theorem actual_wet_root_upper (sup:SupExists (K:=K)){A:Type}{d:Nat}(M:AffineVolumeModel (d+1) K)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hA:M.valid (Body normal off))
 (D:VolumeCentroid M (Body normal off))(hVol:M.vol (Body normal off)=1)
 (t VN:K)(ht:0<t)(hVN:1≤VN)(hWet:M.valid (Wet M (Body normal off) t))
 (hWetVol:t*VN=M.vol (Wet M (Body normal off) t)):
 t*VN≤wetUpperConstant sup (d+1)*posRoot sup (d+1) t:=by
 let r:=2*(power (2:K)⁻¹ (d+1))⁻¹
 let C:=4*(1+power (((d+1:Nat):K)) (d+1))*power r (d+1)
 have h:=centroid_uniform_wet_upper sup M normal off hA D (by rw[hVol];grind) t ht hWet
 rw[hVol,power_one,←hWetVol] at h
 have hP:power (t*VN) (d+1)≤C*t:=by unfold C;grind
 have hW:0<t*VN:=OrderedRing.mul_pos ht (by grind)
 have hPow:0<power (t*VN) (d+1):=R141PoissonAnalytic.power_positive _ hW _
 have hCt:0<C*t:=Std.lt_of_lt_of_le hPow hP
 have hC:0<C:=by
   by_cases hc:0<C
   · exact hc
   · have h:=OrderedRing.mul_nonneg (show 0≤ -C by grind) (Std.le_of_lt ht)
     grind
 have hRoot:=root_mono sup (d+1) (by omega) _ _ hPow hP
 rw[root_eq sup (d+1) (by omega) _ _ hW rfl,root_mul sup (d+1) (by omega) C t hC ht] at hRoot
 exact hRoot
theorem reciprocal_root_threshold (sup:SupExists (K:=K))(d:Nat)(hd:0<d)(x eps:K)(he:0<eps)(h:power eps⁻¹ d≤x):
 (posRoot sup d x)⁻¹≤eps:=by
 have hI:0<eps⁻¹:=Field.IsOrdered.inv_pos_iff.mpr he
 have hRoot:=root_mono sup d hd _ x (R141PoissonAnalytic.power_positive _ hI _) h
 rw[root_eq sup d hd _ eps⁻¹ hI rfl] at hRoot
 have hB:=inverse_order eps⁻¹ _ hI hRoot
 rwa[Field.inv_inv] at hB
theorem uniform_normalized_error_small (sup:SupExists (K:=K))(d:Nat)(hd:0<d)(A B C eps:K)(hC:0≤C)(heps:0<eps):
 ∃N:Nat,32≤N∧∀n:Nat,N≤n→∀t VN:K,0<t→(n:K)*t=1→1≤VN→t*VN≤C*posRoot sup d t→normalizedErrorBound sup n t VN A B≤eps:=by
 let L:=A*A+B*B*C+2*power (64:K) 4
 have hL0:0≤L:=by
   have h1:0≤A*A:=sq_nonneg A
   have h2:=OrderedRing.mul_nonneg (sq_nonneg B) hC
   have h3:=OrderedRing.mul_nonneg (show (0:K)≤2 by grind) (Std.le_of_lt (R141PoissonAnalytic.power_positive (64:K) (by grind) 4))
   unfold L sq at *
   grind
 let η:=eps/(1+eps)/(1+L)
 have he1:0<η:=by
   unfold η
   have h1:=OrderedRing.mul_pos heps (Field.IsOrdered.inv_pos_iff.mpr (show 0<1+eps by grind))
   have h2:=OrderedRing.mul_pos h1 (Field.IsOrdered.inv_pos_iff.mpr (show 0<1+L by grind))
   grind
 have hη1:η≤1:=by
   have h1:0<1+L:=by grind
   have h2:0<1+eps:=by grind
   have h3:η*(1+eps)*(1+L)=eps:=by unfold η;grind
   have h4:=OrderedRing.mul_le_mul_of_nonneg_left (show 1≤1+L by grind) (show 0≤1+eps by grind)
   have h5:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤1+eps by grind) (show 0≤η by grind)
   by_cases hh:η≤1
   · exact hh
   · have h6:=OrderedRing.mul_lt_mul_of_pos_right (show 1<η by grind) h2
     have h7:=OrderedRing.mul_lt_mul_of_pos_right h6 h1
     grind
 have hηL:η*L≤eps:=by
   have h1:0<1+L:=by grind
   have h2:0<1+eps:=by grind
   have h3:η*(1+eps)*(1+L)=eps:=by unfold η;grind
   have h4:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤1+eps by grind) (Std.le_of_lt he1)
   have h5:=OrderedRing.mul_le_mul_of_nonneg_right (show L≤1+L by grind) (Std.le_of_lt he1)
   have h6:=OrderedRing.mul_le_mul_of_nonneg_right h4 (show 0≤1+L by grind)
   grind
 let T:=power η⁻¹ d+power η⁻¹ 2+η⁻¹+32
 have hI:0<η⁻¹:=Field.IsOrdered.inv_pos_iff.mpr he1
 have hP:=R141PoissonAnalytic.power_positive _ hI d
 have hP2:=R141PoissonAnalytic.power_positive _ hI 2
 obtain ⟨N,hN⟩:=arch_from_sup sup T
 have hN32:(32:K)<(N:K):=by unfold T at hN;grind
 have hNat:32≤N:=by
   by_cases h:32≤N
   · exact h
   · have hN':N≤32:=by omega
     have hh:=nat_le (K:=K) hN'
     grind
 refine ⟨N,hNat,?_⟩
 intro n hn t VN ht hLT hVN hWet
 have hCast:=nat_le (K:=K) hn
 have hNd:power η⁻¹ d≤(n:K):=by unfold T at hN;grind
 have hN2:power η⁻¹ 2≤(n:K):=by unfold T at hN;grind
 have hNt:η⁻¹≤(n:K):=by unfold T at hN;grind
 have hn0:0<(n:K):=by grind
 have htInv:t=(n:K)⁻¹:=by grind
 have hrootD:=reciprocal_root_threshold sup d hd (n:K) η he1 hNd
 have hroot2:=reciprocal_root_threshold sup 2 (by omega) (n:K) η he1 hN2
 have hT:=inverse_order η⁻¹ (n:K) hI hNt
 rw[Field.inv_inv,←htInv] at hT
 have ht1:t≤1:=Std.le_trans hT hη1
 have hT2:t*t≤η:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right ht1 (Std.le_of_lt ht)
   exact Std.le_trans (by grind) hT
 have hRt:posRoot sup d t≤η:=by
   rw[htInv,root_inverse sup d hd (n:K) hn0]
   exact hrootD
 have hWetB:=OrderedRing.mul_le_mul_of_nonneg_left hRt hC
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hroot2 (sq_nonneg A)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans hWet hWetB) (sq_nonneg B)
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left hT2 (OrderedRing.mul_nonneg (show (0:K)≤2 by grind) (Std.le_of_lt (R141PoissonAnalytic.power_positive (64:K) (by grind) 4)))
 have hB:normalizedErrorBound sup n t VN A B≤η*L:=by unfold normalizedErrorBound L sq at *;grind
 exact Std.le_trans hB hηL
end R141UniformFixedRates
#print axioms R141UniformFixedRates.fixed_error_normalized

#print axioms R141UniformFixedRates.normalized_error_threshold

#print axioms R141UniformFixedRates.actual_wet_root_upper

#print axioms R141UniformFixedRates.uniform_normalized_error_small

