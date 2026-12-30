import scripts.DefectSourceMcKayCenter
import GeneralizedBulk.Graph.UniformEnsemble
import GeneralizedBulk.LocalLaw.ProvedCoarseInput
/-! Staged source-native high-start endpoint. No HY input or graph
probability hypothesis remains: use the actual product measure and the
pinned source proof. Compile after ProvedCoarseInput is rebuilt. -/
noncomputable section
open MeasureTheory Filter GeneralizedBulk
open scoped Classical Topology BigOperators
namespace Vu.DefectProvedMcKayStart
open GeneralizedBulk.Graph Vu.DefectHighHeightStart Vu.DefectHighHeightCenterLimit
open Vu.DefectSourceMcKayCenter Vu.DefectCanonicalSourceSpectrum Vu.DefectKestenMcKayCavityGlue
theorem actual_center (N : ℕ→ℕ) (d : ℕ) [∀ n,Nonempty (GeneralizedBulk.Graph.RegularGraph (N n) d)]
    (hd : 3≤d) (hN : ∀ n,0<N n) (hlim : Tendsto N atTop atTop)
    (H : ℝ) (hH : 0<H) (hdH : (d:ℝ)<H) (hR : R d<H):
    treePotential d H=Vu.DefectUniformGraphEndpoint.mckayPotential d H :=
  source_center_equal N d hd hN hlim (uniformEnsembleLaw d N) H hH hdH hR
    (uniformEnsembleLaw_map_eval d N)
    ((canonicalSpectralData d N hN hlim).provedHYCoarseInput (uniformEnsembleLaw d N)
      (canonicalSpectralData_uniform d N hN hlim) hd)
local instance localNonempty (k d : ℕ) [Nonempty (GeneralizedBulk.Graph.RegularGraph k d)] :
    Nonempty (Vu.DefectUniformGraphEndpoint.RegularGraph k d) :=
  ⟨asEndpoint (Classical.choice (inferInstance : Nonempty (GeneralizedBulk.Graph.RegularGraph k d)))⟩
open Vu.DefectUniformGraphEndpoint in
theorem actual_high_mckay_char_limit (N : ℕ→ℕ) (d : ℕ)
    [∀ n,Nonempty (GeneralizedBulk.Graph.RegularGraph (N n) d)]
    (hd : 3≤d) (hN : ∀ n,0<N n) (hlim : Tendsto N atTop atTop)
    (H u : ℝ) (hH : 0<H) (hdH : (d:ℝ)<H) (hR : R d<H)
    (b : ℕ→ℝ) (hb : ∀ᶠ n in atTop,0<b n) (hbLim : Tendsto b atTop atTop):
    Tendsto (fun n=>charFun (graphLawMap (N n) d
      (fun g=>(smoothedLogDet g H-(N n:ℝ)*mckayPotential d H)/b n) : Measure ℝ) u) atTop (𝓝 1):=by
  rw [←actual_center N d hd hN hlim H hH hdH hR]
  letI (n:ℕ) : Nonempty (Vu.DefectUniformGraphEndpoint.RegularGraph (N n) d) := localNonempty (N n) d
  exact actual_high_char_limit N d hd hN H u hH hdH hR b hb hbLim
#print axioms actual_center
#print axioms actual_high_mckay_char_limit
end Vu.DefectProvedMcKayStart
