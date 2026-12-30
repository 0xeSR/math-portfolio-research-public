module

public import Vu.StubbornJitter
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Vu.PortSupport

@[expose] public section

/-! Turn finite sign-reflection retention into positive Lebesgue volume
of good continuous jitter, using measure-preserving coordinate reflections. -/
namespace Vu.StubbornJitterVolume

open Finset MeasureTheory
open scoped BigOperators ENNReal
open Classical
open Vu.StubbornJitter Vu.StubbornRoundingSlabs
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def jitterCube : Set (ι → ℝ) := {e | ∀ i, |e i|≤1/2}

lemma jitterCube_eq : (jitterCube : Set (ι → ℝ)) = Set.univ.pi (fun _ => Set.Icc (-(1/2):ℝ) (1/2)) := by
  ext e
  simp only [jitterCube, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, abs_le]

lemma jitterCube_measurable : MeasurableSet (jitterCube : Set (ι → ℝ)) := by
  rw [jitterCube_eq]
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

lemma jitterCube_volume : volume (jitterCube : Set (ι → ℝ)) = 1 := by
  rw [jitterCube_eq, volume_pi, Measure.pi_pi]
  norm_num [Real.volume_Icc]

lemma reflect_measurePreserving (r : ι → Bool) :
    MeasurePreserving (fun e : ι → ℝ => reflect e r) volume volume := by
  unfold reflect
  apply volume_preserving_pi
  intro i
  have hsign : sgn (r i) ≠ 0 := by cases hr : r i <;> norm_num [sgn,hr]
  refine ⟨measurable_const_mul _,?_⟩
  rw [Real.map_volume_mul_left hsign]
  cases hr : r i <;> norm_num [sgn,hr]

lemma reflect_mem_cube (r : ι → Bool) {e : ι → ℝ} (he : e∈jitterCube) :
    reflect e r∈jitterCube := by
  intro i
  have hi := he i
  cases hr : r i <;> simpa [reflect,sgn,hr] using hi

/-- General lower bound: if at least 7/8 of the sign reflections of every
point in the jitter cube enter a measurable set G, its volume is ≥7/8. -/
theorem reflection_volume_lower (G : Set (ι → ℝ)) (hG : MeasurableSet G)
    (h : ∀ e∈(jitterCube : Set (ι → ℝ)),
      7/8 ≤ cubeMass (fun r => reflect e r∈G)) :
    ENNReal.ofReal (7/8:ℝ) ≤ volume G := by
  let N : ℝ≥0∞ := (2:ℝ≥0∞)^(Fintype.card ι)
  let c : ℝ≥0∞ := ENNReal.ofReal (7/8:ℝ)
  let A : (ι → Bool) → Set (ι → ℝ) := fun r => (fun e => reflect e r) ⁻¹' G
  have hA (r : ι → Bool) : MeasurableSet (A r) := hG.preimage (reflect_measurePreserving r).measurable
  have hp : ∀ e : ι → ℝ,
      (jitterCube : Set (ι → ℝ)).indicator (fun _ => c*N) e ≤
        ∑ r : ι → Bool, (A r).indicator (fun _ => (1:ℝ≥0∞)) e := by
    intro e
    by_cases he : e∈(jitterCube : Set (ι → ℝ))
    · rw [Set.indicator_of_mem he]
      have hs := h e he
      unfold cubeMass cubeAvg at hs
      have hs' := (le_div_iff₀ (by positivity : 0<(2:ℝ)^(Fintype.card ι))).mp hs
      have hc := ENNReal.ofReal_le_ofReal hs'
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤7/8), ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),
        ENNReal.ofReal_ofNat,
        ENNReal.ofReal_sum_of_nonneg (fun r _ => by split <;> norm_num)] at hc
      change c*N ≤ _ at hc
      apply hc.trans_eq
      apply sum_congr rfl
      intro r _
      by_cases hr : reflect e r∈G <;> simp [A,hr]
    · rw [Set.indicator_of_notMem he]
      exact zero_le
  have hi := lintegral_mono (μ := (volume : Measure (ι → ℝ))) hp
  rw [lintegral_indicator_const jitterCube_measurable, jitterCube_volume, mul_one,
    lintegral_finset_sum _ (fun r _ => measurable_const.indicator (hA r))] at hi
  have hmeasure (r : ι → Bool) : ∫⁻ e : ι → ℝ,
      (A r).indicator (fun _ => (1:ℝ≥0∞)) e = volume G := by
    rw [lintegral_indicator_const (hA r) 1, one_mul]
    exact (reflect_measurePreserving r).measure_preimage hG.nullMeasurableSet
  simp_rw [hmeasure] at hi
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hi
  change c*N≤N*volume G at hi
  rw [mul_comm c N] at hi
  exact (ENNReal.mul_le_mul_iff_right (by dsimp [N]; positivity) (by simp [N,ENNReal.pow_ne_top])).mp hi

/-- Measurability of the finite sign mass as a function of continuous jitter. -/
lemma jitter_mass_measurable (v : ι → ℝ) (t a : ℝ) :
    Measurable (fun e : ι → ℝ => cubeMass (fun b => |X (fun i => v i+e i) b-t|≤a)) := by
  unfold cubeMass cubeAvg
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro b _
  have hcont : Continuous (fun e : ι → ℝ => |X (fun i => v i+e i) b-t|) := by
    unfold X
    fun_prop
  have hs : MeasurableSet {e : ι → ℝ | |X (fun i => v i+e i) b-t|≤a} :=
    measurableSet_le hcont.measurable measurable_const
  exact measurable_const.indicator hs

def goodJitter (v : ι → ℝ) (t a h : ℝ) : Set (ι → ℝ) :=
  {e | e∈jitterCube ∧ cubeMass (fun b => |X v b-t|≤a)/2 ≤
    cubeMass (fun b => |X (fun i => v i+e i) b-t|≤a+2*h)}

/-- Positive volume of good continuous jitter for an arbitrary input slab.
No continuous coefficient independence/variance axiom enters the proof. -/
theorem jitter_good_volume (v : ι → ℝ) (t a h : ℝ) (hh : 0<h)
    (hn : h^2=(Fintype.card ι:ℝ)) (hp : 0<cubeMass (fun b => |X v b-t|≤a)) :
    ENNReal.ofReal (7/8:ℝ) ≤ volume (goodJitter v t a h) := by
  have hG : MeasurableSet (goodJitter v t a h) :=
    jitterCube_measurable.inter (measurableSet_le measurable_const (jitter_mass_measurable v t (a+2*h)))
  apply reflection_volume_lower _ hG
  intro e he
  have hf := reflected_jitter_retains v e (fun i => he i) t a h hh hn hp
  apply hf.trans_eq
  apply congrArg cubeMass
  funext r
  apply propext
  constructor
  · intro hr
    exact ⟨reflect_mem_cube r he,hr⟩
  · intro hr
    exact hr.2

#print axioms jitterCube_volume
#print axioms reflection_volume_lower
#print axioms jitter_good_volume
end
end Vu.StubbornJitterVolume
