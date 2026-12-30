import SpielmanConeBoundary
import Mathlib.Tactic
open Matrix Set MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal Topology
namespace SmoothedGaussian
namespace ConeBoundary
open DiagonalGap (gaussian_scaled_interval positive_gaussian_interval)

lemma coneBox_measurable (n : ℕ) (σ : ℝ) : MeasurableSet (coneBox n σ) := by
  have he : coneBox n σ =
      ⋂ p : Fin (n+2) × Fin (n+2), (fun g : Flat (n+2) => g p) ⁻¹'
         Icc (σ*boxLo n p.1 p.2) (σ*boxHi n p.1 p.2) := by
    ext g
    simp [coneBox]
  rw [he]
  exact MeasurableSet.iInter (fun p => measurableSet_Icc.preimage (by fun_prop))

noncomputable def coneBoxMass (n : ℕ) : ℝ≥0∞ :=
  ∏ p : Fin (n+2) × Fin (n+2), gaussianReal 0 1 (Icc (boxLo n p.1 p.2) (boxHi n p.1 p.2))

lemma coneBoxMass_positive (n : ℕ) : 0<(coneBoxMass n).toReal := by
  apply ENNReal.toReal_pos
  · unfold coneBoxMass
    apply Finset.prod_ne_zero_iff.mpr
    intro p _
    exact (positive_gaussian_interval _ _ (by unfold boxLo boxHi; split <;> norm_num)).ne'
  · unfold coneBoxMass
    exact ENNReal.prod_ne_top (fun _ _ => measure_ne_top _ _)

lemma coneBox_mass (n : ℕ) (σ : ℝ) (hσ : 0<σ) :
    isotropic (ι:=Fin (n+2) × Fin (n+2)) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0) (coneBox n σ) = coneBoxMass n := by
  unfold isotropic
  rw [Measure.map_apply (f:=WithLp.toLp 2) (MeasurableEquiv.toLp 2 _).measurable (coneBox_measurable n σ)]
  have he : (WithLp.toLp 2) ⁻¹' coneBox n σ =
      univ.pi (fun p : Fin (n+2) × Fin (n+2) => Icc (σ*boxLo n p.1 p.2) (σ*boxHi n p.1 p.2)) := by
    ext g
    rw [Set.mem_univ_pi]
    change (∀ i j : Fin (n+2), g (i,j)∈Icc (σ*boxLo n i j) (σ*boxHi n i j)) ↔ _
    constructor
    · intro h p; exact h p.1 p.2
    · intro h i j; exact h (i,j)
  rw [he,Measure.pi_pi]
  simp_rw [gaussian_scaled_interval σ hσ]
  rfl

/-- Actual Euclidean epsilon-neighborhood of the exact topological boundary. -/
def boundaryNeighborhood {n : ℕ} (K : Set (Vec n)) (ε : ℝ) : Set (Vec n) :=
  {x | ∃ y∈frontier K, ‖x-y‖≤ε}

def printedEvent (n : ℕ) (ε : ℝ) : Set (Flat n) :=
  {g | ((operator n g '' orthant n) ∩ orthant n).Nonempty ∧
        ((operator n g '' orthant n) ∩ boundaryNeighborhood (orthant n) ε).Nonempty}

lemma strong_subset_printed (n : ℕ) (ε : ℝ) (hε : 0≤ε) :
    strongEvent n ⊆ printedEvent n ε := by
  intro g hg
  obtain ⟨⟨x,hx,hix,hxne⟩,⟨y,hy,hby,hyne⟩⟩ := hg
  exact ⟨⟨operator n g x,⟨x,hx,rfl⟩,interior_subset hix⟩,
    ⟨operator n g y,⟨y,hy,rfl⟩,⟨operator n g y,hby,by simpa using hε⟩⟩⟩

lemma printed_positive_probability (n : ℕ) (σ : ℝ) (hσ : 0<σ) (ε : ℝ) (hε : 0≤ε) :
    (coneBoxMass n).toReal ≤
      (isotropic (ι:=Fin (n+2) × Fin (n+2)) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0)).real (printedEvent (n+2) ε) := by
  have h := measureReal_mono
    (μ:=isotropic (ι:=Fin (n+2) × Fin (n+2)) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0))
    ((box_subset_strong n σ hσ).trans (strong_subset_printed (n+2) ε hε))
  simpa only [Measure.real,coneBox_mass n σ hσ] using h

/-- At every admissible square dimension and fixed positive noise, no finite
prefactor times any positive power of epsilon/sigma can bound the printed event. -/
theorem no_printed_cone_tail (n : ℕ) (σ : ℝ) (hσ : 0<σ) :
    ¬ ∃ c k : ℝ, 0<c ∧ 0<k ∧ ∀ ε : ℝ, 0<ε →
      (isotropic (ι:=Fin (n+2) × Fin (n+2)) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0)).real (printedEvent (n+2) ε) ≤
        c*(ε/σ)^k := by
  rintro ⟨c,k,hc,hk,h⟩
  have hcont : Continuous (fun ε : ℝ => c*(ε/σ)^k) :=
    continuous_const.mul ((continuous_id.div_const σ).rpow_const (fun _ => Or.inr hk.le))
  have he : Tendsto (fun ε : ℝ => c*(ε/σ)^k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hx : c*((0:ℝ)/σ)^k=0 := by simp [Real.zero_rpow hk.ne']
    have hh : Tendsto (fun ε : ℝ => c*(ε/σ)^k) (𝓝[>] (0:ℝ)) (𝓝 (c*((0:ℝ)/σ)^k)) :=
      hcont.continuousAt.continuousWithinAt
    rw [hx] at hh
    exact hh
  have hlt := he.eventually (Iio_mem_nhds (coneBoxMass_positive n))
  have hp : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hell⟩ := (hp.and hlt).exists
  exact (not_lt_of_ge ((printed_positive_probability n σ hσ ε hε.le).trans (h ε hε))) hell

#print axioms printed_positive_probability
#print axioms no_printed_cone_tail
end ConeBoundary
end SmoothedGaussian
