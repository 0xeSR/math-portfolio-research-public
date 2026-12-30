import scripts.DefectActualDiskReference
import scripts.DefectActualHYEnvelopeLimit
/-! The original all-z HY graph event controls the whole upper circle.
The slight enlargement d↦d+4 appears only in a deterministic envelope
with the already proved log-weighted decay; the graph degree never changes. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualMicroscopicHYError
 Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYEnvelopeLimit
namespace Vu.DefectActualDiskError
theorem bound (d N p:ℕ) (β C:ℝ) (z:ℂ) (hd:3≤d) (hN:1≤N) (hC:0≤C) (hz:0<z.im)
    (hr:|z.re|≤1) (hL:1≤Real.log (N:ℝ)) (hX:Real.log (N:ℝ)^(2*p)≤(N:ℝ)*z.im):
    error 12 C d N (logarithmicRadius β d N) z≤C*band (d+4) N p β:=by
  let L:=Real.log (N:ℝ);let r:=logarithmicRadius β d N
  have hs:1≤spectralScale z:=by
    unfold spectralScale edgeDistance
    have h₁:1≤|z.re-2|:=by rw [abs_of_nonpos (by linarith [le_abs_self z.re])];linarith [le_abs_self z.re]
    have h₂:1≤|z.re+2|:=by rw [abs_of_nonneg (by linarith [neg_le_abs z.re])];linarith [neg_le_abs z.re]
    exact (le_min h₁ h₂).trans (le_add_of_nonneg_right hz.le)
  have hf:2≤factor (d+4):=by
    apply Real.le_sqrt_of_sq_le;push_cast;have h:(3:ℝ)≤d:=by exact_mod_cast hd
    linarith
  have hm:(graphKestenMcKayReference d z).im≤factor (d+4):=
    (Complex.im_le_norm _).trans ((kestenMcKayTransform_norm_le_two d hd z hz).trans hf)
  have hm0:0≤(graphKestenMcKayReference d z).im:=(kestenMcKayTransform_im_pos d _ _ hz (semicircleRoot_im_pos hz).le).le
  have he0:0≤baseErrorTerms d N r z.im (graphKestenMcKayReference d z).im:=by unfold baseErrorTerms;positivity
  have hh:=scalar_terms L ((N:ℝ)*z.im) _ (factor (d+4)) p hL hX hm0 hm
  have hq:((d-1:ℕ):ℝ)≤((d+4-1:ℕ):ℝ):=by exact_mod_cast (show d-1≤d+4-1 by omega)
  have hb:baseErrorTerms d N r z.im (graphKestenMcKayReference d z).im≤
     ((d+4-1:ℕ):ℝ)/(N:ℝ)^β+(Real.sqrt (factor (d+4))+1)/L^p:=by
    unfold baseErrorTerms;rw [add_assoc]
    exact add_le_add ((logarithmicRadius_inverse_bound β d N hd hN).trans (div_le_div_of_nonneg_right hq (by positivity))) hh
  unfold error;rw [realSourcePaperError_eq_graph 12 d N _ hd z hz]
  apply mul_le_mul_of_nonneg_left _ hC
  have hL0:0≤L:=by linarith
  have h96:L^(8*(12:ℝ))=L^96:=by rw [show 8*(12:ℝ)=((96:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have h0:0≤L^96*baseErrorTerms d N r z.im (graphKestenMcKayReference d z).im:=mul_nonneg (pow_nonneg hL0 _) he0
  change scalarScale (spectralScale z) (inflateError L (L^(8*(12:ℝ))*_) (spectralScale z))≤_
  rw [h96];refine (scalar_flat _ _ hs (inflateError_nonnegative h0)).trans ?_
  refine (inflateError_le_of_base hL h0 ?_)
  change L^4*(L^96*_)≤_
  calc
    _=L^100*baseErrorTerms d N r z.im (graphKestenMcKayReference d z).im:=by ring
    _≤_:=mul_le_mul_of_nonneg_left hb (pow_nonneg hL0 _)
#print axioms bound
end Vu.DefectActualDiskError
