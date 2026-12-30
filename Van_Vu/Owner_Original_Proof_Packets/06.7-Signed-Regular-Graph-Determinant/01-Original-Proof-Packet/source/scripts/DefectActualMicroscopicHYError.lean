import scripts.DefectActualHYMarkedDeletion
import LocalLaw.RealErrorParameters
import LocalLaw.ParameterGrowth
/-! Explicit original-source error on the actual center line. At
N Im z ≥ (log N)^(2p), the normalized HY error has no hidden number of
vertices or height in its constant. With the admissible a=12 the
logarithmic prefactor is precisely (log N)^100 in this crude envelope. -/
noncomputable section
open LocalLaw
open scoped Classical
open Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualHYMarkedDeletion
namespace Vu.DefectActualMicroscopicHYError
theorem scalar_flat (s e:ℝ) (hs:1≤s) (he:0≤e): scalarScale s e≤e:=by
  unfold scalarScale
  have hh:1≤Real.sqrt (s+e):=Real.le_sqrt_of_sq_le (by nlinarith)
  apply (div_le_iff₀ (by linarith : 0<Real.sqrt (s+e))).mpr
  simpa using mul_le_mul_of_nonneg_left hh he

theorem scalar_terms (L X M C:ℝ) (p:ℕ) (hL:1≤L) (hX:L^(2*p)≤X) (hM:0≤M) (hc:M≤C):
    Real.sqrt (M/X)+(X^(2/3:ℝ))⁻¹≤(Real.sqrt C+1)/L^p:=by
  have hL0:0<L:=by linarith
  have hx1:1≤X:=(one_le_pow₀ hL).trans hX
  have hx:0<X:=by linarith
  have hscale:L^p≤Real.sqrt X:=Real.le_sqrt_of_sq_le (by simpa [←pow_mul,Nat.mul_comm] using hX)
  have hr:Real.sqrt X≤X^(2/3:ℝ):=by
    rw [Real.sqrt_eq_rpow];exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  rw [Real.sqrt_div hM,←one_div,add_div]
  exact add_le_add (div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hc) (pow_pos hL0 _) hscale)
    (one_div_le_one_div_of_le (pow_pos hL0 _) (hscale.trans hr))

theorem actual_error (d N p:ℕ) (β η:ℝ) (hd:3≤d) (hN:1≤N) (hη:0<η)
    (hL:1≤Real.log (N:ℝ)) (hX:(Real.log (N:ℝ))^(2*p)≤(N:ℝ)*(param d η).im):
    scalarScale (spectralScale (param d η)) (realGraphPaperError 12 d N (logarithmicRadius β d N) (param d η))≤
      Real.log (N:ℝ)^100*(((d-1:ℕ):ℝ)/(N:ℝ)^β+(Real.sqrt (factor d)+1)/(Real.log (N:ℝ))^p):=by
  let L:=Real.log (N:ℝ)
  let z:=param d η
  let r:=logarithmicRadius β d N
  have hz:0<z.im:=by simpa [z,param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
  have hs:1≤spectralScale z:=by
    have h0:z.re=0:=by simp [z,param,Complex.div_ofReal_re,Complex.mul_re]
    unfold spectralScale edgeDistance
    rw [h0];norm_num;linarith
  have hMc:graphKestenMcKayReference d z=(factor d:ℂ)*center d η:=normalized_center d η hd hη
  have hm : (graphKestenMcKayReference d z).im≤factor d:=by
    have hh:=Complex.im_le_norm (graphKestenMcKayReference d z)
    rw [hMc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (factor_pos d hd)] at hh
    rw [hMc]
    exact hh.trans (by simpa using mul_le_mul_of_nonneg_left (center_norm d η hd hη) (factor_pos d hd).le)
  have hm0:0≤(graphKestenMcKayReference d z).im:=(kestenMcKayTransform_im_pos d _ _ hz (semicircleRoot_im_pos hz).le).le
  have he0:0≤baseErrorTerms d N r z.im (graphKestenMcKayReference d z).im:=by
    unfold baseErrorTerms;positivity
  have hh:=scalar_terms L ((N:ℝ)*z.im) _ (factor d) p hL hX hm0 hm
  have hbase:baseErrorTerms d N r z.im (graphKestenMcKayReference d z).im≤
      ((d-1:ℕ):ℝ)/(N:ℝ)^β+(Real.sqrt (factor d)+1)/L^p:=by
    unfold baseErrorTerms
    rw [add_assoc];exact add_le_add (logarithmicRadius_inverse_bound β d N hd hN) hh
  have hL0:0≤L:=by linarith
  have h96:L^(8*(12:ℝ))=L^96:=by rw [show 8*(12:ℝ)=((96:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have h0:0≤L^96*baseErrorTerms d N r z.im (graphKestenMcKayReference d z).im:=mul_nonneg (pow_nonneg hL0 _) he0
  change scalarScale (spectralScale z) (inflateError L (L^(8*(12:ℝ))*_) (spectralScale z))≤_
  rw [h96]
  refine (scalar_flat _ _ hs (inflateError_nonnegative h0)).trans ?_
  refine (inflateError_le_of_base hL h0 ?_)
  change L^4*(L^96*_)≤_
  calc
    _=L^100*baseErrorTerms d N r z.im (graphKestenMcKayReference d z).im:=by ring
    _≤_:=mul_le_mul_of_nonneg_left hbase (pow_nonneg hL0 _)
#print axioms scalar_flat
#print axioms scalar_terms
#print axioms actual_error
end Vu.DefectActualMicroscopicHYError
