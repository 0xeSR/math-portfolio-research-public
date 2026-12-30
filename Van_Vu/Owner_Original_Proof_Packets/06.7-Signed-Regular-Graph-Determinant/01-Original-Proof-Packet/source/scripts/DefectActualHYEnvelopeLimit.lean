import scripts.DefectActualMicroscopicHYError
import scripts.DefectActualVariableRadiusTail
import scripts.DefectActualLiteralSourceCaps
/-! Actual analytic error goes to zero (even after a specified logarithmic
weight), while the short-radius tail is a positive power of height.
Both are on the same original deterministic mesoscopic window. -/
noncomputable section
open LocalLaw Filter
open scoped Classical Topology
open Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualMicroscopicHYError
  Vu.DefectActualLiteralSourceCaps Vu.DefectActualVariableRadiusTail Vu.DefectActualLocalStarScale
  Vu.DefectActualMarkedTreeReference Vu.DefectActualHYMarkedDeletion
namespace Vu.DefectActualHYEnvelopeLimit
def band (d N p:ℕ) (β:ℝ):ℝ:=Real.log (N:ℝ)^100*(((d-1:ℕ):ℝ)/(N:ℝ)^β+
  (Real.sqrt (factor d)+1)/Real.log (N:ℝ)^p)
theorem weighted (d p k:ℕ) (β:ℝ) (hβ:0<β) (hp:100+k<p):
    Tendsto (fun N:ℕ=>Real.log (N:ℝ)^k*band d N p β) atTop (𝓝 0):=by
  let a:=100+k
  have hleft:Tendsto (fun N:ℕ=>Real.log (N:ℝ)^a/(N:ℝ)^β) atTop (𝓝 0):=by
    simpa only [Real.rpow_natCast] using ((log_rpow_isLittleO_nat (a:ℝ) β hβ).tendsto_div_nhds_zero)
  have hL:Tendsto (fun N:ℕ=>Real.log (N:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff:0<p-a:=by dsimp [a];omega
  have hright:=tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (α:=ℝ) (n:=p-a) hdiff.ne').comp hL)
  have he:(fun N:ℕ=>Real.log (N:ℝ)^k*band d N p β)=ᶠ[atTop] (fun N:ℕ=>
    ((d-1:ℕ):ℝ)*(Real.log (N:ℝ)^a/(N:ℝ)^β)+(Real.sqrt (factor d)+1)*(Real.log (N:ℝ)^(p-a))⁻¹):=by
    filter_upwards [hL.eventually_gt_atTop 0] with N hN
    let L:=Real.log (N:ℝ)
    have hLn:L≠0:=hN.ne'
    have ha:a+(p-a)=p:=Nat.add_sub_of_le (by omega)
    have hp' : L^p=L^a*L^(p-a):=by rw [←pow_add,ha]
    change L^k*(L^100*(_+_/L^p))=_
    have hpow:L^k*L^100=L^a:=by rw [←pow_add,Nat.add_comm]
    rw [←mul_assoc,hpow,mul_add,hp']
    change L^a*(((d-1:ℕ):ℝ)/(N:ℝ)^β)+L^a*((Real.sqrt (factor d)+1)/(L^a*L^(p-a)))=_
    field_simp [hLn];ring
  apply Tendsto.congr' he.symm
  simpa using (hleft.const_mul ((d-1:ℕ):ℝ)).add (hright.const_mul (Real.sqrt (factor d)+1))

theorem source_band (d N p:ℕ) (β η C:ℝ) (hd:3≤d) (hN:1≤N) (hη:0<η) (hC:0≤C)
    (hL:1≤Real.log (N:ℝ)) (hX:Real.log (N:ℝ)^(2*p)≤(N:ℝ)*(param d η).im):
    error 12 C d N (logarithmicRadius β d N) (param d η)≤C*band d N p β:=by
  unfold error;rw [realSourcePaperError_eq_graph 12 d N _ hd _ (by
    simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd))]
  exact mul_le_mul_of_nonneg_left (actual_error d N p β η hd hN hη hL hX) hC

theorem common_bound (d N p:ℕ) (β γ η C:ℝ) (hd:3≤d) (hN:1≤N) (hη:0<η) (h1:η≤1) (hγ:0≤γ) (hC:0≤C)
    (hL:1≤Real.log (N:ℝ)) (hX:Real.log (N:ℝ)^(2*p)≤(N:ℝ)*(param d η).im):
    err d (radius d γ η) η (error 12 C d N (logarithmicRadius β d N) (param d η))≤
     (C*band d N p β+|referenceRadiusConstant d| *((d:ℝ)-1)*(2*η)^(exponent d γ))/factor d:=by
  apply div_le_div_of_nonneg_right _ (factor_pos d hd).le
  unfold gap;apply add_le_add (source_band d N p β η C hd hN hη hC hL hX)
  let r:=radius d γ η
  have hd':(3:ℝ)≤d:=by exact_mod_cast hd
  have h0:0≤physicalTransfer d (param d η):=by unfold physicalTransfer;positivity
  have hp:=pow_le_pow_left₀ h0 (physicalTransfer_le_critical d (param d η)) (2*r)
  have hr:((Real.sqrt ((d:ℝ)-1))⁻¹)^(2*r)=(((d:ℝ)-1)^r)⁻¹:=by
    rw [pow_mul,inv_pow,Real.sq_sqrt (by linarith),inv_pow]
  rw [hr] at hp
  exact ((mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg h0 _)).trans
    (mul_le_mul_of_nonneg_left (hp.trans (decay d hd γ η hγ hη h1)) (abs_nonneg _))).trans_eq (by ring)
#print axioms weighted
#print axioms source_band
#print axioms common_bound
end Vu.DefectActualHYEnvelopeLimit
