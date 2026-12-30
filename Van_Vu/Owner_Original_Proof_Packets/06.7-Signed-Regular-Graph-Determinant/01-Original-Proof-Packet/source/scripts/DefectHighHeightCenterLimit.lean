import scripts.DefectHighHeightCenter
import scripts.DefectHighHeightChar
import Mathlib.Analysis.SpecificLimits.Basic

/-! Center identification on any sequence of actual finite regular graphs
from normalized spectral-potential convergence on majority good sets,
and pointwise characteristic convergence at the initial high height. -/
noncomputable section
open scoped Classical BigOperators Topology ENNReal
open Filter MeasureTheory ProbabilityTheory
namespace Vu.DefectHighHeightCenterLimit
open Vu.DefectHighHeightStart Vu.DefectHighHeightCenter Vu.DefectHighHeightChar

theorem actual_center_equal (N : ℕ→ℕ) (d : ℕ)
    [∀ n,Nonempty (LocalLaw.RegularGraph (N n) d)]
    (hd : 3≤d) (hN : ∀ n,0<N n) (hlim : Tendsto N atTop atTop)
    (H L : ℝ) (hH : 0<H) (hdH : (d:ℝ)<H) (hR : R d<H)
    (err : ℕ→ℝ) (herr : Tendsto err atTop (𝓝 0))
    (good : ∀ n,Finset (LocalLaw.RegularGraph (N n) d))
    (hg : ∀ᶠ n in atTop, (Fintype.card (LocalLaw.RegularGraph (N n) d):ℝ)≤2*((good n).card:ℝ))
    (hp : ∀ᶠ n in atTop,∀ g∈good n,
      |Vu.DefectUniformGraphEndpoint.smoothedLogDet (asEndpoint g) H/(N n:ℝ)-L|≤err n) :
    treePotential d H=L := by
  let k := 2*((C d*ratio d H/2)/(1-ratio d H))
  apply center_equal_of_error_tendsto _ _ (fun n=>err n+k/(N n:ℝ))
  · filter_upwards [hg,hp] with n hgn hpn
    exact actual_tree_center_compare hd (hN n) H L (err n) hH hdH hR (good n) hgn hpn
  · have hh := (tendsto_const_div_atTop_nhds_zero_nat k).comp hlim
    simpa using herr.add hh

open Vu.DefectUniformGraphEndpoint in
theorem actual_high_char_limit (N : ℕ→ℕ) (d : ℕ)
    [∀ n,Nonempty (RegularGraph (N n) d)]
    (hd : 3≤d) (hN : ∀ n,0<N n)
    (H u : ℝ) (hH : 0<H) (hdH : (d:ℝ)<H) (hR : R d<H)
    (b : ℕ→ℝ) (hb : ∀ᶠ n in atTop,0<b n) (hlim : Tendsto b atTop atTop) :
    Tendsto (fun n => charFun (graphLawMap (N n) d
      (fun g=>(smoothedLogDet g H-(N n:ℝ)*treePotential d H)/b n) : Measure ℝ) u) atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g:=fun n=>(2*|u|/b n)*((C d*ratio d H/2)/(1-ratio d H)))
    (Eventually.of_forall fun _=>dist_nonneg) ?_ ?_
  · filter_upwards [hb] with n hbn
    rw [dist_eq_norm]
    exact actual_high_char_bound hd (hN n) H (b n) u hH hdH hR hbn
  · let k := (C d*ratio d H/2)/(1-ratio d H)
    have hh : Tendsto (fun n=>2*|u|/b n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hlim).const_mul (2*|u|)
    simpa [k] using hh.mul_const k
#print axioms actual_center_equal
#print axioms actual_high_char_limit
end Vu.DefectHighHeightCenterLimit
