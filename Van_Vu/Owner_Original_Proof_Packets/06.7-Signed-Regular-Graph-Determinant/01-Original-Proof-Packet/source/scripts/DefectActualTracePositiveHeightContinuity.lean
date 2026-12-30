import scripts.DefectActualTraceRootCoercivity
import scripts.DefectActualBicyclicFlux
/-! The height-independent cutoff leaves a genuine integrable finite graph statistic.
The argument uses the actual Hermitian eigenvalues at every graph, no spectral
cutoff or set-valued measurability input. -/
noncomputable section
open LocalLaw Matrix Set MeasureTheory Filter
open scoped BigOperators Classical Topology
open Vu.DefectActualEdgeResolventMoments Vu.DefectActualSpectralLog Vu.DefectActualSimpleSwitchRatio
 Vu.DefectActualTreeCavityNormalization Vu.DefectActualTraceRootCoercivity Vu.DefectUniformGraphEndpoint
 Vu.DefectActualBicyclicFlux
namespace Vu.DefectActualTracePositiveHeightContinuity
variable {N d:ℕ}
theorem trace (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (η:ℝ) (hη:0<η):ContinuousAt (signal G) η:=by
  let A:=G.val.adjMatrix ℂ
  have herm:A.IsHermitian:=shifted_adjacency_hermitian G
  let f:=fun (t:ℝ)=>(∑i:Fin N,(((herm.eigenvalues i:ℂ)-(t:ℂ)*Complex.I)⁻¹))/(N:ℂ)
  have he:f=ᶠ[𝓝 η] signal G:=by
    filter_upwards [lt_mem_nhds hη] with t ht
    exact congrArg (fun z:ℂ=>z/(N:ℂ)) (shifted_inverse_spectral_trace A herm t ht).symm
  apply ContinuousAt.congr _ he
  unfold f;apply ContinuousAt.div_const
  apply tendsto_finset_sum Finset.univ;intro i _
  apply ContinuousAt.inv₀ (by fun_prop)
  exact shifted_eigenvalue_nonzero _ η hη
theorem root (d:ℕ) (η:ℝ) (hd:3≤d) (hη:0<η):ContinuousAt (center d) η:=by
  have hu:=Vu.DefectTransportCoefficient.cavityU_continuousAt d η hd hη.le
  have hre : ContinuousAt (fun t:ℝ=>cavityU d t/(1+(cavityU d t)^2)) η:=
    hu.div (continuousAt_const.add (hu.pow 2)) (by positivity)
  have hc:ContinuousAt (fun t:ℝ=>((cavityU d t/(1+(cavityU d t)^2):ℝ):ℂ)*Complex.I) η:=
    (Complex.continuous_ofReal.continuousAt.comp hre).mul continuousAt_const
  apply hc.congr
  filter_upwards [lt_mem_nhds hη] with t ht;exact (imaginary_center d t hd ht).symm
theorem energy (R:ℕ) (η:ℝ) (hd:3≤d) (hη:0<η):
  ContinuousAt (fun t:ℝ=>(𝔼 G:Vu.DefectUniformGraphEndpoint.RegularGraph N d,if good R G then ‖signal G t-center d t‖^2 else 0)) η:=by
  simp only [Fintype.expect_eq_sum_div_card]
  apply ContinuousAt.div_const
  apply tendsto_finset_sum Finset.univ;intro G _
  by_cases h:good R G
  · simp only [if_pos h];exact ((trace G η hη).sub (root d η hd hη)).norm.pow 2
  · simp only [if_neg h];exact continuousAt_const
theorem integrable (R:ℕ) (lo hi:ℝ) (hd:3≤d) (hlo:0<lo) (hh:lo≤hi):
  IntervalIntegrable (fun η:ℝ=>(N:ℝ)*(𝔼 G:Vu.DefectUniformGraphEndpoint.RegularGraph N d,if good R G then ‖signal G η-center d η‖^2 else 0)) volume lo hi:=by
  apply ContinuousOn.intervalIntegrable_of_Icc hh
  intro x hx
  exact (continuousAt_const.mul (energy R x hd (hlo.trans_le hx.1))).continuousWithinAt
#print axioms trace
#print axioms root
#print axioms energy
#print axioms integrable
end Vu.DefectActualTracePositiveHeightContinuity
