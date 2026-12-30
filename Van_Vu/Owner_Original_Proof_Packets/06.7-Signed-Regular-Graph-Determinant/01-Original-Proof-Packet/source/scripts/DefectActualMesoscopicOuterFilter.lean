import scripts.DefectActualMesoscopicPolynomialFilter
import GeneralizedBulk.Graph.PolynomialVariance
noncomputable section
open GeneralizedBulk Set MeasureTheory
open scoped BigOperators Classical
open Vu.DefectActualMesoscopicPolynomialFilter GeneralizedBulk.External
namespace Vu.DefectActualMesoscopicOuterFilter
def decay(l a:ℝ):ℝ:=1-a^2/l^2
theorem rate (l a:ℝ)(ha:0<a)(hl:a<l):0≤decay l a ∧ decay l a<1:=by
 have hp:=ha.trans hl;unfold decay;constructor
 · apply sub_nonneg.mpr;apply (div_le_one (sq_pos_of_pos hp)).mpr;exact pow_le_pow_left₀ ha.le hl.le 2
 · exact sub_lt_self _ (div_pos (sq_pos_of_pos ha) (sq_pos_of_pos hp))
theorem exterior (M:ℕ)(l x η a:ℝ)(ha:0<a)(hl:a<l)(hx:|x|≤l)(hax:a≤|x|):
 ‖residual M l ((η:ℂ)*Complex.I) x‖≤(decay l a)^M/a:=by
 have hp:=ha.trans hl
 have hsq:a^2≤x^2:=by rw [←sq_abs x];exact pow_le_pow_left₀ ha.le hax 2
 have ht:=point M l x η (decay l a) hp hx (rate l a ha hl).1 (sub_le_sub_left (div_le_div_of_nonneg_right hsq (sq_nonneg l)) 1)
 have hv:a≤‖(x:ℂ)-(η:ℂ)*Complex.I‖:=by
   apply hax.trans;simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,zero_mul,sub_zero] using Complex.abs_re_le_norm ((x:ℂ)-(η:ℂ)*Complex.I)
 exact ht.trans (div_le_div_of_nonneg_left (pow_nonneg (rate l a ha hl).1 _) ha hv)
theorem actual {d:ℕ}{N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω](D:RegularSpectralData d N Ω)(n:ℕ)(ω:Ω)
 (M:ℕ)(l a η:ℝ)(ha:0<a)(hl:a<l)(hd:(d:ℝ)≤l)(S:Finset (Fin (N n)))(hx:∀k∈S,a≤|D.eigenvalue n ω k|)(v w:Fin (N n)):
 ‖D.spectralCompression n ω S (fun k=>residual M l ((η:ℂ)*Complex.I) (D.eigenvalue n ω k)) v w‖≤(decay l a)^M/a:=by
 apply D.spectralCompression_norm_le
 · exact div_nonneg (pow_nonneg (rate l a ha hl).1 _) ha.le
 · exact fun k hk=>exterior M l _ η a ha hl ((D.eigenvalue_abs_le_degree n ω k).trans hd) (hx k hk)
#print axioms rate
#print axioms exterior
#print axioms actual
end Vu.DefectActualMesoscopicOuterFilter
