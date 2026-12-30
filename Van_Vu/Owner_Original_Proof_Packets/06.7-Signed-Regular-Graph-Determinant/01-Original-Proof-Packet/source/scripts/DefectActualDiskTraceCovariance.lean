import scripts.DefectActualDiskError
import scripts.DefectActualSourceHYCap
/-! Nonconjugated covariance correction on the actual pinned all-spectral
HY event. Uniformly above the native lower cutoff, its dangerous K²
trace is O_d(1+b_N/eta), with b_N log N tending to zero. -/
noncomputable section
open LocalLaw Matrix Metric Set Filter
open scoped BigOperators Classical Topology
open Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualHolomorphicTrace
 Vu.DefectActualWeightedCross Vu.DefectActualConditionalSwitchDrift Vu.DefectActualCovarianceTraces
 Vu.DefectActualDiskReference Vu.DefectActualHYEnvelopeLimit Vu.DefectActualLiteralSourceCaps
namespace Vu.DefectActualDiskTraceCovariance
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem geometry (d:ℕ) (η:ℝ) (hd:3≤d) (hη:0<η) (h1:η≤1) (z:ℂ) (hz:z∈sphere (Z η) (η/2)):
    let f:=factor d;let w:=z/(f:ℂ)
    0<w.im ∧ |w.re|≤1 ∧ η/(2*f)≤w.im ∧ ‖z‖≤3*η/2:=by
  intro f w
  have hf:0<f:=factor_pos d hd
  have hf1:1≤f:=by
    apply Real.le_sqrt_of_sq_le
    have h:(3:ℝ)≤d:=by exact_mod_cast hd
    norm_num;linarith
  have he:‖z-Z η‖=η/2:=by simpa only [mem_sphere,dist_eq_norm] using hz
  have hi:=Complex.abs_im_le_norm (z-Z η)
  have hr:=Complex.abs_re_le_norm (z-Z η)
  have h₁:(Z η).im=η:=by simp [Z,Complex.mul_im]
  have h₀:(Z η).re=0:=by simp [Z,Complex.mul_re]
  rw [he,Complex.sub_im,h₁] at hi
  rw [he,Complex.sub_re,h₀,sub_zero] at hr
  have hZI:η/2≤z.im:=by have:=neg_le_of_abs_le hi;linarith
  have hwn:η/(2*f)≤w.im:=by
    rw [show w.im=z.im/f from Complex.div_ofReal_im ..]
    rw [←div_div];exact div_le_div_of_nonneg_right hZI hf.le
  refine ⟨(by positivity : 0<η/(2*f)).trans_le hwn,?_,hwn,?_⟩
  · rw [show w.re=z.re/f from Complex.div_ofReal_re ..,abs_div,abs_of_pos hf];apply (div_le_iff₀ hf).mpr
    linarith
  · have hh:=norm_add_le (z-Z η) (Z η)
    rw [sub_add_cancel,he,show ‖Z η‖=η by simp [Z,Real.norm_eq_abs,abs_of_pos hη]] at hh;linarith
theorem actual (G:Graph N d) (η β C:ℝ) (hd:3≤d) (hN:1≤N) (hC:0≤C) (hη:0<η) (h1:η≤1)
    (hL:1≤Real.log (N:ℝ)) (hX:Real.log (N:ℝ)^400≤(N:ℝ)*(η/(2*factor d)))
    (hp:∀w:ℂ,0<w.im→Real.log (N:ℝ)^400/(N:ℝ)≤w.im→
       RealSourceLocalLawAt (by omega) 12 (logarithmicRadius β d N) C w (G:LocalLaw.RegularGraph N d)):
    ‖(resolvent G η*resolvent G η).trace/(N:ℂ)‖≤2*C*band (d+4) N 200 β/(factor d*η)+18/(factor d)^2:=by
  let f:=factor d;have hf:0<f:=factor_pos d hd
  let E:=C*band (d+4) N 200 β/f+9*η/f^2;let B:=boundary d/(f:ℂ)
  have circles(z:ℂ)(hz:z∈sphere (Z η) (η/2)):‖m G z-B‖≤E:=by
    let w:=z/(f:ℂ)
    have gg:=geometry d η hd hη h1 z hz
    have hw:0<w.im:=gg.1
    have hz':0<z.im:=half_disk η hη (sphere_subset_closedBall hz)
    have hn:0<(N:ℝ):=by exact_mod_cast hN
    have hwX:Real.log (N:ℝ)^400≤(N:ℝ)*w.im:=hX.trans (mul_le_mul_of_nonneg_left gg.2.2.1 hn.le)
    have hguard:=hp w hw ((div_le_iff₀ hn).mpr (by simpa only [mul_comm] using hwX))
    have hε:=Vu.DefectActualDiskError.bound d N 200 β C w hd hN hC hw gg.2.1 hL hwX
    apply (literal G z hd hz' 12 C _ hguard).trans
    dsimp only [E];apply add_le_add (div_le_div_of_nonneg_right hε hf.le) (div_le_div_of_nonneg_right _ (sq_nonneg _))
    linarith only [gg.2.2.2]
  have hh:=actual_half_disk_trace G η E hη (fun _=>B) (differentiableOn_const B) circles
  simp only [deriv_const,sub_zero] at hh
  exact hh.trans_eq (by dsimp only [E,f];field_simp [hf.ne',hη.ne'];ring)
#print axioms geometry
#print axioms actual
end Vu.DefectActualDiskTraceCovariance
