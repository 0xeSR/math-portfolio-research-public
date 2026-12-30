import scripts.DefectHighHeightCenterLimit
import scripts.DefectKestenMcKayCavityGlue
import scripts.DefectCanonicalSourceSpectrum
import scripts.DefectFiniteMajority
import GeneralizedBulk.Graph.KestenMcKayLogPotential
import GeneralizedBulk.Spectral.TreePotential

/-! McKay centering identified from the actual source canonical graph
law and source rigidity log-potential estimate. Source HY input still
has to be instantiated by its independently-replayed proof adapter. -/
noncomputable section
open MeasureTheory Filter GeneralizedBulk
open scoped Classical Topology ENNReal BigOperators
namespace Vu.DefectSourceMcKayCenter
open Vu.DefectHighHeightStart Vu.DefectHighHeightCenterLimit Vu.DefectKestenMcKayCavityGlue
open Vu.DefectFiniteMajority Vu.DefectCanonicalSourceSpectrum
open GeneralizedBulk.KestenMcKay GeneralizedBulk.Spectral
open GeneralizedBulk.Graph

theorem regularizedPotential_eq_mckay (d : ℕ) (H : ℝ) (hd : 3≤d) (hH : 0<H) :
    regularizedPotential d 0 H=Vu.DefectUniformGraphEndpoint.mckayPotential d H := by
  have hd' : (3:ℝ)≤d := by exact_mod_cast hd
  have hp : treeSpectralPoint (d:ℝ) (g d H)=(H:ℂ)*Complex.I := by
    simpa only [treeSpectralPoint,Complex.ofReal_sub,Complex.ofReal_one] using spectral_point d H hd hH
  have hh := regularizedPotential_treeSpectralPoint (d:ℝ) hd' (g d H) (g_ne_zero d H hd hH)
    (cavity_small d H hd hH) (by rw [hp]; simpa [Complex.mul_im] using hH)
  rw [hp] at hh
  simpa [Complex.mul_re,Complex.mul_im,primitive_equals_mckay d H hd hH] using hh

theorem source_center_equal
    (N : ℕ→ℕ) (d : ℕ) [∀ n,Nonempty (GeneralizedBulk.Graph.RegularGraph (N n) d)]
    (hd : 3≤d) (hN : ∀ n,0<N n) (hlim : Tendsto N atTop atTop)
    (P : Measure (UniformEnsemble d N)) [IsProbabilityMeasure P]
    (H : ℝ) (hH : 0<H) (hdH : (d:ℝ)<H) (hR : R d<H)
    (hmap : ∀ n,Measure.map (fun ω : UniformEnsemble d N=>ω n) P=regularGraphLaw (N n) d)
    (Q : External.HYCoarseInput (canonicalSpectralData d N hN hlim) P
      ((canonicalSpectralData d N hN hlim).kestenMcKayQuantile (by exact_mod_cast hd))) :
    treePotential d H=Vu.DefectUniformGraphEndpoint.mckayPotential d H := by
  letI (n : ℕ) : Nonempty (LocalLaw.RegularGraph (N n) d) :=
    ⟨Classical.choice (inferInstance : Nonempty (GeneralizedBulk.Graph.RegularGraph (N n) d))⟩
  let L := Vu.DefectUniformGraphEndpoint.mckayPotential d H
  let k := (|(d:ℝ)-radius d|+4*radius d)
  let err (n : ℕ) : ℝ := (N n:ℝ)^(-Q.rigidity_exponent)/H+k/((N n:ℝ)*H)
  let good (n : ℕ) : Finset (GeneralizedBulk.Graph.RegularGraph (N n) d) :=
    Finset.univ.filter fun x => |Vu.DefectUniformGraphEndpoint.smoothedLogDet (localGraph x) H/(N n:ℝ)-L|≤err n
  have hlimR : Tendsto (fun n=>(N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hlim
  have hlim1 := ((tendsto_rpow_neg_atTop Q.rigidity_exponent_pos).comp hlimR).div_const H
  have hlim2 : Tendsto (fun n=>k/((N n:ℝ)*H)) atTop (𝓝 0) := by
    have hh := ((tendsto_const_div_atTop_nhds_zero_nat k).comp hlim).div_const H
    simpa [div_div] using hh
  have herr : Tendsto err atTop (𝓝 0) := by simpa [err] using hlim1.add hlim2
  have hbound : Tendsto (fun n=>Q.events.constant*(N n:ℝ)^(-Q.events.exponent)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop Q.events.exponent_pos).comp hlimR).const_mul Q.events.constant
  have hg : ∀ᶠ n in atTop,(Fintype.card (GeneralizedBulk.Graph.RegularGraph (N n) d):ℝ)≤2*((good n).card:ℝ) := by
    filter_upwards [eventually_ge_atTop Q.events.threshold,hbound.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn hsmall
    have hfail : P (Q.events.good n)ᶜ≤ENNReal.ofReal (1/2:ℝ) :=
      (Q.events.failure_bound n hn).trans (ENNReal.ofReal_le_ofReal hsmall.le)
    apply majority_of_uniform_map P (fun ω : UniformEnsemble d N=>ω n) (measurable_pi_apply n)
      (hmap n) (good n) (Q.events.good n) (Q.events.measurable_good n) hfail
    intro ω hω
    have hp := (canonicalSpectralData d N hN hlim).HY_kestenMcKay_logPotential
      (by exact_mod_cast hd) Q n hn ω hω 0 H hH
    rw [regularizedPotential_eq_mckay d H hd hH] at hp
    have hlog : Vu.DefectUniformGraphEndpoint.smoothedLogDet (localGraph (ω n)) H =
        ∑ i : Fin (N n),regularizedLog 0 H ((canonicalSpectralData d N hN hlim).eigenvalue n ω i) := by
      rw [source_smoothed_logdet (ω n) H hH]
      simp [Vu.DefectSpectralLogDeriv.logTerm,regularizedLog,canonicalSpectralData]
    simpa [good,L,err,k,hlog] using hp
  have hp : ∀ᶠ n in atTop,∀ x∈good n,
      |Vu.DefectUniformGraphEndpoint.smoothedLogDet (asEndpoint x) H/(N n:ℝ)-L|≤err n := by
    filter_upwards [] with n x hx
    exact (Finset.mem_filter.mp hx).2
  exact actual_center_equal N d hd hN hlim H L hH hdH hR err herr good hg hp

#print axioms regularizedPotential_eq_mckay
#print axioms source_center_equal
end Vu.DefectSourceMcKayCenter
