import R141GaussianSteinSolution
import R141CylinderCountTransfer
namespace R141KolmogorovBridge
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141QuantizedMarks R141Wasserstein R141GaussianSteinSolution R141GaussianIntegral R141ScalarStein R141RealExponential
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def cdfIndicator (z:K)(x:K):K:=indicator (fun t=>t≤z) x
noncomputable def ramp (z eps x:K):K:=open Classical in if x≤z then eps else if x≤z+eps then z+eps-x else 0
theorem ramp_nonnegative (z eps x:K)(he:0<eps):0≤ramp z eps x:=by unfold ramp;split;grind;split<;>grind
theorem ramp_upper (z eps x:K)(he:0<eps):ramp z eps x≤eps:=by unfold ramp;split;grind;split<;>grind
theorem ramp_lip (z eps:K)(he:0<eps):LipschitzOne (ramp z eps):=by
 intro a b
 have hB:Bound (mag (a-b)) (ramp z eps a-ramp z eps b):=by
   unfold ramp mag Bound
   split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> grind
 have h0:0≤mag (a-b):=mag_nonneg _
 have hSq:sq (ramp z eps a-ramp z eps b)≤sq (mag (a-b)):=by
   unfold Bound at hB
   unfold sq
   by_cases h:0≤ramp z eps a-ramp z eps b
   · have h1:=OrderedRing.mul_le_mul_of_nonneg_right hB.2 h
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left hB.2 h0
     grind
   · have hh:0≤ -(ramp z eps a-ramp z eps b):=by grind
     have h' : -(ramp z eps a-ramp z eps b)≤mag (a-b):=by grind
     have h1:=OrderedRing.mul_le_mul_of_nonneg_right h' hh
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left h' h0
     grind
 rw[show sq (mag (a-b))=(a-b)*(a-b) by unfold sq;rw[mag_sq]] at hSq
 exact hSq
theorem ramp_sandwich (z eps x:K)(he:0<eps):
 eps*cdfIndicator z x≤ramp z eps x∧ramp z eps x≤eps*cdfIndicator (z+eps) x:=by
 classical
 by_cases h:x≤z
 · unfold ramp cdfIndicator
   rw[if_pos h,ind_eq_one (fun t=>t≤z) x h,ind_eq_one (fun t=>t≤z+eps) x (by grind)]
   grind
 · by_cases h':x≤z+eps
   · unfold ramp cdfIndicator
     rw[if_neg h,if_pos h',ind_eq_zero (fun t=>t≤z) x h,ind_eq_one (fun t=>t≤z+eps) x h']
     grind
   · unfold ramp cdfIndicator
     rw[if_neg h,if_neg h',ind_eq_zero (fun t=>t≤z) x h,ind_eq_zero (fun t=>t≤z+eps) x h']
     grind
def NormalValid (sup:SupExists (K:=K))(P:TailIntegral K)(h:K→K):Prop:=
 P.valid (fun t=>h t*rho sup t)∧P.valid (fun t=>h (-t)*rho sup t)
theorem normal_mean_mono (sup:SupExists (K:=K))(P:TailIntegral K)(h g:K→K)(hh:NormalValid sup P h)(hg:NormalValid sup P g)
 (hA:1≤P.I (rho sup))(hHG:∀t,h t≤g t):normalMean sup P h≤normalMean sup P g:=by
 unfold normalMean
 have h1:=P.monotone _ _ hh.1 hg.1 (fun t _=>OrderedRing.mul_le_mul_of_nonneg_right (hHG t) (Std.le_of_lt (kernel_positive sup 0 t)))
 have h2:=P.monotone _ _ hh.2 hg.2 (fun t _=>OrderedRing.mul_le_mul_of_nonneg_right (hHG (-t)) (Std.le_of_lt (kernel_positive sup 0 t)))
 have h3:0≤(2*P.I (rho sup))⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 exact OrderedRing.mul_le_mul_of_nonneg_right (by grind) h3
theorem normal_scale (sup:SupExists (K:=K))(P:TailIntegral K)(c:K)(h:K→K)(hh:NormalValid sup P h):
 NormalValid sup P (fun x=>c*h x)∧normalMean sup P (fun x=>c*h x)=c*normalMean sup P h:=by
 have e1:(fun t=>c*h t*rho sup t)=(fun t=>c*(h t*rho sup t)):=by funext t;grind
 have e2:(fun t=>c*h (-t)*rho sup t)=(fun t=>c*(h (-t)*rho sup t)):=by funext t;grind
 constructor
 · unfold NormalValid
   rw[e1,e2]
   exact ⟨P.scale _ _ hh.1,P.scale _ _ hh.2⟩
 · unfold normalMean
   rw[e1,e2,P.linear_scale _ _ hh.1,P.linear_scale _ _ hh.2]
   grind
noncomputable def gaussianCDF (sup:SupExists (K:=K))(P:TailIntegral K)(z:K):K:=normalMean sup P (cdfIndicator z)
-- Ordinary half-line integration of an interval and of its reflection.
structure HalfLineIntervals (P:TailIntegral K):Prop where
 valid_forward:∀a b,P.valid (indicator (fun t=>a<t∧t≤b))
 valid_reverse:∀a b,P.valid (indicator (fun t=>a< -t∧ -t≤b))
 total_length:∀a b,a≤b→P.I (indicator (fun t=>a<t∧t≤b))+P.I (indicator (fun t=>a< -t∧ -t≤b))=b-a
theorem cdf_difference_indicator (a b x:K)(hab:a≤b):cdfIndicator b x-cdfIndicator a x=indicator (fun t=>a<t∧t≤b) x:=by
 classical
 unfold cdfIndicator
 by_cases ha:x≤a
 · rw[ind_eq_one (fun t=>t≤a) x ha,ind_eq_one (fun t=>t≤b) x (Std.le_trans ha hab),ind_eq_zero (fun t=>a<t∧t≤b) x (by intro h;grind)]
   grind
 · by_cases hb:x≤b
   · rw[ind_eq_zero (fun t=>t≤a) x ha,ind_eq_one (fun t=>t≤b) x hb,ind_eq_one (fun t=>a<t∧t≤b) x ⟨by grind,hb⟩]
     grind
   · rw[ind_eq_zero (fun t=>t≤a) x ha,ind_eq_zero (fun t=>t≤b) x hb,ind_eq_zero (fun t=>a<t∧t≤b) x (fun h=>hb h.2)]
     grind
theorem gaussian_cdf_gap (sup:SupExists (K:=K))(P:TailIntegral K)(I:HalfLineIntervals P)
 (hA:1≤P.I (rho sup))(a b:K)(hab:a≤b)(ha:NormalValid sup P (cdfIndicator a))(hb:NormalValid sup P (cdfIndicator b)):
 gaussianCDF sup P b-gaussianCDF sup P a≤b-a:=by
 let J:=fun t=>cdfIndicator (K:=K) b t*rho sup t-cdfIndicator a t*rho sup t
 let J':=fun t=>cdfIndicator (K:=K) b (-t)*rho sup t-cdfIndicator a (-t)*rho sup t
 have hJ:P.valid J:=by
   have e:J=(fun t=>cdfIndicator b t*rho sup t+(-1:K)*(cdfIndicator a t*rho sup t)):=by funext t;unfold J;grind
   rw[e];exact P.add _ _ hb.1 (P.scale (-1) _ ha.1)
 have hJ':P.valid J':=by
   have e:J'=(fun t=>cdfIndicator b (-t)*rho sup t+(-1:K)*(cdfIndicator a (-t)*rho sup t)):=by funext t;unfold J';grind
   rw[e];exact P.add _ _ hb.2 (P.scale (-1) _ ha.2)
 have hE:P.I J=P.I (fun t=>cdfIndicator b t*rho sup t)-P.I (fun t=>cdfIndicator a t*rho sup t):=by
   have e:J=(fun t=>cdfIndicator b t*rho sup t+(-1:K)*(cdfIndicator a t*rho sup t)):=by funext t;unfold J;grind
   rw[e,P.linear_add _ _ hb.1 (P.scale (-1) _ ha.1),P.linear_scale _ _ ha.1];grind
 have hE':P.I J'=P.I (fun t=>cdfIndicator b (-t)*rho sup t)-P.I (fun t=>cdfIndicator a (-t)*rho sup t):=by
   have e:J'=(fun t=>cdfIndicator b (-t)*rho sup t+(-1:K)*(cdfIndicator a (-t)*rho sup t)):=by funext t;unfold J';grind
   rw[e,P.linear_add _ _ hb.2 (P.scale (-1) _ ha.2),P.linear_scale _ _ ha.2];grind
 have hJb:P.I J≤P.I (indicator (fun t=>a<t∧t≤b)):=by
   apply P.monotone _ _ hJ (I.valid_forward a b)
   intro t ht
   have he:J t=(cdfIndicator b t-cdfIndicator a t)*rho sup t:=by unfold J;grind
   rw[he,cdf_difference_indicator a b t hab]
   have h:=OrderedRing.mul_le_mul_of_nonneg_left (rho_global_bound sup t).2 (ind_pos (K:=K) (fun t=>a<t∧t≤b) t)
   grind
 have hJb':P.I J'≤P.I (indicator (fun t=>a< -t∧ -t≤b)):=by
   apply P.monotone _ _ hJ' (I.valid_reverse a b)
   intro t ht
   have he:J' t=(cdfIndicator b (-t)-cdfIndicator a (-t))*rho sup t:=by unfold J';grind
   rw[he,cdf_difference_indicator a b (-t) hab]
   have h:=OrderedRing.mul_le_mul_of_nonneg_left (rho_global_bound sup t).2 (ind_pos (K:=K) (fun t=>a<t∧t≤b) (-t))
   have e:indicator (K:=K) (fun t=>a<t∧t≤b) (-t)=indicator (fun t=>a< -t∧ -t≤b) t:=by
     classical
     by_cases h:a< -t∧ -t≤b
     · rw[ind_eq_one (fun t=>a<t∧t≤b) (-t) h,ind_eq_one (fun t=>a< -t∧ -t≤b) t h]
     · rw[ind_eq_zero (fun t=>a<t∧t≤b) (-t) h,ind_eq_zero (fun t=>a< -t∧ -t≤b) t h]
   rw[e] at h ⊢
   grind
 have hLen:=I.total_length a b hab
 have hSum:P.I J+P.I J'≤b-a:=by grind
 have hDen:0<(2*P.I (rho sup)):=by grind
 have hI:0≤(2*P.I (rho sup))⁻¹:=Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hDen)
 have hI1:(2*P.I (rho sup))⁻¹≤1:=by
   have h:=R141MarkedOccupancy.inverse_order (1:K) (2*P.I (rho sup)) (by grind) (by grind)
   grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hSum hI
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hI1 (show 0≤b-a by grind)
 unfold gaussianCDF normalMean
 rw[hE,hE'] at h1
 grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tuple_scale_constant {X:Type}(P:Expectation X K)(n:Nat)(f:(Fin n→X)→K)(hf:tupleAdmissible P n f)(c:K):
 tupleAdmissible P n (fun xs=>c*f xs)∧tupleAverage P n (fun xs=>c*f xs)=c*tupleAverage P n f:=by
 induction n with
 |zero=>exact ⟨trivial,rfl⟩
 |succ n ih=>
   have h1:∀x,tupleAdmissible P n (fun xs=>f (prepend x xs)):=hf.1
   have h2:P.valid (fun x=>tupleAverage P n (fun xs=>f (prepend x xs))):=hf.2
   have h3:=fun x=>ih (fun xs=>f (prepend x xs)) (h1 x)
   have he:(fun x:X=>tupleAverage P n (fun xs=>c*f (prepend x xs)))=(fun x=>c*tupleAverage P n (fun xs=>f (prepend x xs))):=by funext x;exact (h3 x).2
   constructor
   · change (∀x:X,tupleAdmissible P n (fun xs=>c*f (prepend x xs)))∧P.valid (fun x=>tupleAverage P n (fun xs=>c*f (prepend x xs)))
     exact ⟨fun x=>(h3 x).1,by rw[he];exact P.scale c _ h2⟩
   · change P.E (fun x=>tupleAverage P n (fun xs=>c*f (prepend x xs)))=c*P.E (fun x=>tupleAverage P n (fun xs=>f (prepend x xs)))
     rw[he,P.linear_scale _ _ h2]
theorem scaled_cdf_bound (eps R x y:K)(he:0<eps)(hP:eps*(x-y)≤R+eps*eps)(hN:eps*(y-x)≤R+eps*eps):Bound (R*eps⁻¹+eps) (x-y):=by
 have heI:=Field.IsOrdered.inv_pos_iff.mpr he
 have hP':=OrderedRing.mul_le_mul_of_nonneg_right hP (Std.le_of_lt heI)
 have hN':=OrderedRing.mul_le_mul_of_nonneg_right hN (Std.le_of_lt heI)
 have h1:eps*(x-y)*eps⁻¹=x-y:=by grind
 have h2:eps*(y-x)*eps⁻¹=y-x:=by grind
 have h3:(R+eps*eps)*eps⁻¹=R*eps⁻¹+eps:=by grind
 rw[h1,h3] at hP'
 rw[h2,h3] at hN'
 unfold Bound;grind
theorem actual_tuple_kolmogorov_bound (sup:SupExists (K:=K)){X:Type}(P:Expectation X K)(n:Nat)(Z:(Fin n→X)→K)
 (Pgauss:TailIntegral K)(I:HalfLineIntervals Pgauss)
 (hA:1≤Pgauss.I (rho sup))(hGCDF:∀z,NormalValid sup Pgauss (cdfIndicator z))
 (hGTest:∀h,LipschitzOne h→NormalValid sup Pgauss h)
 (hCDF:∀z,tupleAdmissible P n (fun xs=>cdfIndicator z (Z xs)))
 (hTest:∀h,LipschitzOne h→tupleAdmissible P n (fun xs=>h (Z xs)))
 (R:K)(hNormal:∀h,LipschitzOne h→Bound R (tupleAverage P n (fun xs=>h (Z xs))-normalMean sup Pgauss h))
 (eps:K)(he:0<eps)(z:K):
 Bound (R*eps⁻¹+eps) (tupleAverage P n (fun xs=>cdfIndicator z (Z xs))-gaussianCDF sup Pgauss z):=by
 let U:=ramp z eps
 let L:=ramp (z-eps) eps
 let C:=tupleAverage P n (fun xs=>cdfIndicator z (Z xs))
 let Φ:=gaussianCDF sup Pgauss z
 have hUL:=ramp_lip z eps he
 have hLL:=ramp_lip (z-eps) eps he
 have hU:=hNormal U hUL
 have hL:=hNormal L hLL
 have hx:(z-eps)+eps=z:=by grind
 have hS1:=tuple_scale_constant P n (fun xs=>cdfIndicator z (Z xs)) (hCDF z) eps
 have hS2:=tuple_scale_constant P n (fun xs=>cdfIndicator z (Z xs)) (hCDF z) eps
 have hCU:=tuple_mono P n (fun xs=>eps*cdfIndicator z (Z xs)) (fun xs=>U (Z xs)) hS1.1 (hTest U hUL) (fun xs=>(ramp_sandwich z eps (Z xs) he).1)
 rw[hS1.2] at hCU
 have hCL:=tuple_mono P n (fun xs=>L (Z xs)) (fun xs=>eps*cdfIndicator z (Z xs)) (hTest L hLL) hS2.1 (fun xs=>by
   have h: L (Z xs)≤eps*cdfIndicator ((z-eps)+eps) (Z xs):=(ramp_sandwich (z-eps) eps (Z xs) he).2
   rwa[hx] at h)
 rw[hS2.2] at hCL
 have hGup:=normal_scale sup Pgauss eps (cdfIndicator (z+eps)) (hGCDF _)
 have hGlo:=normal_scale sup Pgauss eps (cdfIndicator (z-eps)) (hGCDF _)
 have hGU:=normal_mean_mono sup Pgauss U (fun x=>eps*cdfIndicator (z+eps) x) (hGTest U hUL) hGup.1 hA (fun x=>(ramp_sandwich z eps x he).2)
 rw[hGup.2] at hGU
 have hGL:=normal_mean_mono sup Pgauss (fun x=>eps*cdfIndicator (z-eps) x) L hGlo.1 (hGTest L hLL) hA (fun x=>(ramp_sandwich (z-eps) eps x he).1)
 rw[hGlo.2] at hGL
 have hGapU:=gaussian_cdf_gap sup Pgauss I hA z (z+eps) (by grind) (hGCDF _) (hGCDF _)
 have hGapL:=gaussian_cdf_gap sup Pgauss I hA (z-eps) z (by grind) (hGCDF _) (hGCDF _)
 change gaussianCDF sup Pgauss (z+eps)-Φ≤z+eps-z at hGapU
 change Φ-gaussianCDF sup Pgauss (z-eps)≤z-(z-eps) at hGapL
 have hM1:=OrderedRing.mul_le_mul_of_nonneg_left hGapU (Std.le_of_lt he)
 have hM2:=OrderedRing.mul_le_mul_of_nonneg_left hGapL (Std.le_of_lt he)
 change eps*C≤tupleAverage P n (fun xs=>U (Z xs)) at hCU
 change tupleAverage P n (fun xs=>L (Z xs))≤eps*C at hCL
 change normalMean sup Pgauss U≤eps*gaussianCDF sup Pgauss (z+eps) at hGU
 change eps*gaussianCDF sup Pgauss (z-eps)≤normalMean sup Pgauss L at hGL
 unfold Bound at hU hL
 have hP:eps*(C-Φ)≤R+eps*eps:=by grind
 have hN:eps*(Φ-C)≤R+eps*eps:=by grind
 exact scaled_cdf_bound eps R C Φ he hP hN
end R141KolmogorovBridge
#print axioms R141KolmogorovBridge.gaussian_cdf_gap

#print axioms R141KolmogorovBridge.actual_tuple_kolmogorov_bound

