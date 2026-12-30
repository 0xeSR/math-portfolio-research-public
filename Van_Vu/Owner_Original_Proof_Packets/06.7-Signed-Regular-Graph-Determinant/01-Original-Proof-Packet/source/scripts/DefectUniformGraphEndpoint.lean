import scripts.DefectLevyBridge
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Conditional endpoint theorem for the actual uniform regular graph

The sample space and finite uniform measure are literally the simple
labelled regular graph subtype and normalized sum of Dirac measures,
matching the author external source GeneralizedBulk.Graph.UniformSwitching.
The determinant is the actual adjacency matrix determinant over ℝ;
the smoothed one is the complex determinant of A - iη I.

Only the mathematical graph-specific stochastic transport, smoothing,
and nonsingularity estimates are hypotheses.  No graph theorem or proof
of these hypotheses is asserted; this file provides the exact endpoint
interface for incremental discharge, not a formalized resolution of Vu 6.7.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators Classical
namespace Vu.DefectUniformGraphEndpoint

open Vu.DefectLevyBridge

/-- Same literal finite model as the external HHW author source. -/
def RegularGraph (N d : ℕ) := {G : SimpleGraph (Fin N) // G.IsRegularOfDegree d}

instance (N d : ℕ) : Fintype (RegularGraph N d) := by
  classical
  unfold RegularGraph
  infer_instance

instance (N d : ℕ) : MeasurableSpace (RegularGraph N d) := ⊤
instance (N d : ℕ) : MeasurableSingletonClass (RegularGraph N d) := ⟨fun _ => trivial⟩

def finiteUniform (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  (Fintype.card α : ENNReal)⁻¹ • ∑ a : α, Measure.dirac a

theorem finiteUniform_isProbability (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] : IsProbabilityMeasure (finiteUniform α) := by
  constructor
  simp [finiteUniform, Measure.smul_apply, Finset.sum_apply]
  apply ENNReal.inv_mul_cancel
  · exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  · exact ENNReal.natCast_ne_top _

def regularGraphLaw (N d : ℕ) : Measure (RegularGraph N d) := finiteUniform _

instance regularGraphLaw_isProbability (N d : ℕ) [Nonempty (RegularGraph N d)] :
    IsProbabilityMeasure (regularGraphLaw N d) := finiteUniform_isProbability _

theorem regularGraphLaw_singleton (N d : ℕ) (g : RegularGraph N d) :
    regularGraphLaw N d {g} = (Fintype.card (RegularGraph N d) : ENNReal)⁻¹ := by
  classical
  simp [regularGraphLaw, finiteUniform, Measure.smul_apply, Finset.sum_apply,
    Set.indicator_apply]

def graphProbability (N d : ℕ) [Nonempty (RegularGraph N d)] :
    ProbabilityMeasure (RegularGraph N d) :=
  ⟨regularGraphLaw N d, inferInstance⟩

/-- Full labelled adjacency determinant, no deleted eigenvalues. -/
def detReal {N d : ℕ} (g : RegularGraph N d) : ℝ :=
  g.val.adjMatrix ℝ |>.det

def logDetReal {N d : ℕ} (g : RegularGraph N d) : ℝ :=
  Real.log |detReal g|

def smoothedLogDet {N d : ℕ} (g : RegularGraph N d) (η : ℝ) : ℝ :=
  Real.log ‖(g.val.adjMatrix ℂ -
    ((η : ℂ)*Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ)).det‖

/-- Actual Kesten–McKay potential in its cavity parameter form. -/
def cavityU (d : ℕ) (η : ℝ) : ℝ :=
  2 / (η + Real.sqrt (η^2 + 4*((d:ℝ)-1)))

def mckayPotential (d : ℕ) (η : ℝ) : ℝ :=
  -Real.log (cavityU d η) - ((d:ℝ)-2)/2 * Real.log (1+(cavityU d η)^2)

def center (d : ℕ) : ℝ :=
  (((d:ℝ)-1)*Real.log ((d:ℝ)-1)-((d:ℝ)-2)*Real.log (d:ℝ))/2

theorem cavityU_zero (d : ℕ) (hd : 3 ≤ d) :
    cavityU d 0 = 1 / Real.sqrt ((d:ℝ)-1) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < (d:ℝ)-1 := by linarith
  unfold cavityU
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_mul (by norm_num : 0≤(4:ℝ))]
  rw [show Real.sqrt (4:ℝ) = 2 by norm_num]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hq)]

theorem mckayPotential_zero (d : ℕ) (hd : 3 ≤ d) :
    mckayPotential d 0 = center d := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < (d:ℝ)-1 := by linarith
  have hd0 : 0 < (d:ℝ) := by linarith
  have hs : Real.sqrt ((d:ℝ)-1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hq)
  unfold mckayPotential center
  rw [cavityU_zero d hd, div_pow, one_pow, Real.sq_sqrt hq.le,
    Real.log_div one_ne_zero hs, Real.log_one, Real.log_sqrt hq.le]
  rw [show 1+1/((d:ℝ)-1) = (d:ℝ)/((d:ℝ)-1) by field_simp [ne_of_gt hq],
    Real.log_div (ne_of_gt hd0) (ne_of_gt hq)]
  ring

def etaLower (N B : ℕ) : ℝ := (Real.log (N:ℝ))^B/N

def realNormalized (N d : ℕ) (g : RegularGraph N d) : ℝ :=
  (logDetReal g-(N:ℝ)*center d) / Real.sqrt (Real.log (N:ℝ))

def smoothNormalized (N d B : ℕ) (g : RegularGraph N d) : ℝ :=
  (smoothedLogDet g (etaLower N B)-(N:ℝ)*mckayPotential d (etaLower N B)) /
    Real.sqrt (Real.log (N:ℝ))

/-- The law is the push-forward of the actual uniform graph distribution. -/
def graphLawMap (N d : ℕ) [Nonempty (RegularGraph N d)]
    (f : RegularGraph N d → ℝ) : ProbabilityMeasure ℝ :=
  (graphProbability N d).map (measurable_of_finite f).aemeasurable

def realLaw (N d : ℕ) [Nonempty (RegularGraph N d)] : ProbabilityMeasure ℝ :=
  graphLawMap N d (realNormalized N d)

def smoothLaw (N d B : ℕ) [Nonempty (RegularGraph N d)] : ProbabilityMeasure ℝ :=
  graphLawMap N d (smoothNormalized N d B)

theorem char_graphLawMap (N d : ℕ) [Nonempty (RegularGraph N d)]
    (f : RegularGraph N d → ℝ) (u : ℝ) :
    charFun (graphLawMap N d f : Measure ℝ) u =
      ∫ g, phase u (f g) ∂regularGraphLaw N d := by
  rw [char_eq_phase_integral]
  change (∫ x, phase u x ∂(Measure.map f (regularGraphLaw N d))) = _
  exact integral_map (measurable_of_finite f).aemeasurable
    (by unfold phase; fun_prop : Continuous (phase u)).aestronglyMeasurable

theorem phase_add (u x y : ℝ) :
    phase u (x+y) = phase u x * phase u y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_sub_norm (u x y : ℝ) :
    ‖phase u x-phase u y‖ = ‖phase u (x-y)-1‖ := by
  have h : phase u x = phase u (x-y)*phase u y := by
    rw [← phase_add, sub_add_cancel]
  calc
    _ = ‖(phase u (x-y)-1)*phase u y‖ := by rw [h, sub_mul, one_mul]
    _ = _ := by rw [norm_mul, phase_norm, mul_one]

theorem phase_sub_le_two (u x y : ℝ) : ‖phase u x-phase u y‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans_eq (by simp [phase_norm]; norm_num)

/-- A finite probability measure places no moment requirement on either
observable. Only bounded phases and the bad-event probability are used. -/
theorem finite_phase_difference_bound {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f g : Ω → ℝ) (u a b : ℝ) (ha : 0 ≤ a)
    (hsmall : ∀ x, |f x-g x| ≤ b → ‖phase u (f x)-phase u (g x)‖ ≤ a) :
    ‖(∫ x, phase u (f x) ∂μ)-(∫ x, phase u (g x) ∂μ)‖ ≤
      a+2*μ.real {x | b < |f x-g x|} := by
  classical
  let bad : Set Ω := {x | b < |f x-g x|}
  have hbad : MeasurableSet bad := (Set.toFinite bad).measurableSet
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  calc
    _ ≤ ∫ x, ‖phase u (f x)-phase u (g x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, a+bad.indicator (fun _ => (2:ℝ)) x ∂μ := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro x
      change ‖phase u (f x)-phase u (g x)‖ ≤ a+bad.indicator (fun _ => (2:ℝ)) x
      by_cases hx : x ∈ bad
      · rw [Set.indicator_of_mem hx]
        linarith [phase_sub_le_two u (f x) (g x)]
      · rw [Set.indicator_of_not_mem hx, add_zero]
        apply hsmall x
        exact le_of_not_gt hx
    _ = _ := by
      rw [integral_add (integrable_const _) Integrable.of_finite, integral_indicator_const _ hbad]
      simp [smul_eq_mul, mul_comm, bad]

/-- Exact phase transfer from convergence in probability on a sequence of
finite regular-graph spaces. This is the probabilistic smoothing endpoint;
the model-specific bound that verifies its hypothesis is still separate. -/
theorem graph_phase_transfer (N : ℕ → ℕ) (d B : ℕ)
    [∀ n, Nonempty (RegularGraph (N n) d)]
    (hsmooth : ∀ b > 0, Tendsto
      (fun n => (regularGraphLaw (N n) d).real
        {g | b < |realNormalized (N n) d g-smoothNormalized (N n) d B g|})
      atTop (𝓝 0)) (u : ℝ) :
    Tendsto (fun n => charFun (realLaw (N n) d : Measure ℝ) u -
      charFun (smoothLaw (N n) d B : Measure ℝ) u) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hc : Continuous (phase u) := by unfold phase; fun_prop
  obtain ⟨δ,hδ,hδlim⟩ := (Metric.continuousAt_iff.mp (hc.continuousAt (x := (0:ℝ))))
    (ε/2) (by positivity)
  have ht : ∀ᶠ n in atTop, (regularGraphLaw (N n) d).real
      {g | δ/2 < |realNormalized (N n) d g-smoothNormalized (N n) d B g|} < ε/4 :=
    (hsmooth (δ/2) (by positivity)).eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε/4))
  filter_upwards [ht] with n hn
  rw [dist_zero_right]
  simp only [realLaw,smoothLaw,char_graphLawMap]
  have hb := finite_phase_difference_bound (regularGraphLaw (N n) d)
    (realNormalized (N n) d) (smoothNormalized (N n) d B) u (ε/2) (δ/2)
    (by positivity) (by
      intro g hg
      rw [phase_sub_norm]
      have hh : dist (realNormalized (N n) d g-smoothNormalized (N n) d B g) 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        linarith
      have H := hδlim hh
      simpa [dist_eq_norm, phase] using H.le)
  exact hb.trans_lt (by linarith)

structure StochasticEstimates (N : ℕ → ℕ) (d B : ℕ)
    [∀ n, Nonempty (RegularGraph (N n) d)] : Prop where
  degree_ge_three : 3 ≤ d
  sizes_tend_to_infinity : Tendsto N atTop atTop
  transport : ∀ u : ℝ, Tendsto
    (fun n => charFun (smoothLaw (N n) d B : Measure ℝ) u) atTop
    (𝓝 (Real.exp (-(u^2)/2) : ℂ))
  smoothing : ∀ b > 0, Tendsto
    (fun n => (regularGraphLaw (N n) d).real
      {g | b < |realNormalized (N n) d g-smoothNormalized (N n) d B g|})
    atTop (𝓝 0)
  nonsingularity : Tendsto
    (fun n => (regularGraphLaw (N n) d).real {g | detReal g = 0}) atTop (𝓝 0)

/-- CONDITIONAL actual uniform simple graph endpoint. The three
graph-specific stochastic fields in StochasticEstimates are open proof
obligations here; this theorem claims only their rigorous implication. -/
theorem determinant_magnitude_limit_of_estimates (N : ℕ → ℕ) (d B : ℕ)
    [∀ n, Nonempty (RegularGraph (N n) d)]
    (h : StochasticEstimates N d B) :
    Tendsto (fun n => realLaw (N n) d) atTop (𝓝 standardNormal) ∧
      Tendsto (fun n => (regularGraphLaw (N n) d).real {g | detReal g = 0}) atTop (𝓝 0) := by
  refine ⟨?_, h.nonsingularity⟩
  apply weak_of_standard_normal_char
  intro u
  have H := (graph_phase_transfer N d B h.smoothing u).add (h.transport u)
  simpa only [sub_add_cancel, zero_add] using H

#print axioms regularGraphLaw_singleton
#print axioms mckayPotential_zero
#print axioms char_graphLawMap
#print axioms finite_phase_difference_bound
#print axioms graph_phase_transfer
#print axioms determinant_magnitude_limit_of_estimates

end Vu.DefectUniformGraphEndpoint
