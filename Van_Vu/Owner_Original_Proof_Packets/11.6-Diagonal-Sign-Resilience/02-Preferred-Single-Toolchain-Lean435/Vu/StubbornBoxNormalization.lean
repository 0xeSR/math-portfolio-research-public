module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Vu.PortSupport

@[expose] public section

/-! Product of normalized one-dimensional interval Lebesgue measures equals
one normalized restriction of ambient Lebesgue measure to the box. -/
namespace Vu.StubbornBoxNormalization
open MeasureTheory Finset
open scoped BigOperators ENNReal
open Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

def intervalBox (l u : ι → ℝ) : Set (ι → ℝ) := Set.univ.pi (fun i => Set.Ioc (l i) (u i))

def scaledInterval (c : ℝ≥0∞) (l u : ℝ) : Measure ℝ :=
  c • volume.restrict (Set.Ioc l u)

theorem pi_scaled_interval_eq (c : ℝ≥0∞) (hc : c≠⊤) (l u : ι → ℝ) :
    Measure.pi (fun i => scaledInterval c (l i) (u i)) =
      c^(Fintype.card ι) • (volume.restrict (intervalBox l u)) := by
  letI hfin (i : ι) : IsFiniteMeasure (scaledInterval c (l i) (u i)) :=
    ⟨by
      rw [scaledInterval, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) ENNReal.ofReal_lt_top⟩
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, smul_eq_mul, intervalBox, volume_pi, Measure.restrict_pi_pi, Measure.pi_pi]
  simp_rw [scaledInterval, Measure.smul_apply, smul_eq_mul]
  rw [prod_mul_distrib, prod_const, card_univ]

lemma intervalBox_measurable (l u : ι → ℝ) : MeasurableSet (intervalBox l u) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

theorem normalized_box_apply (m : ℝ) (hm : 0<m) (l : ι → ℝ)
    (E : Set (ι → ℝ)) (hE : MeasurableSet E) (hsub : E⊆intervalBox l (fun i => l i+m)) :
    Measure.pi (fun i => scaledInterval (ENNReal.ofReal (1/m)) (l i) (l i+m)) E =
      (ENNReal.ofReal (1/m))^(Fintype.card ι) * volume E := by
  rw [pi_scaled_interval_eq _ ENNReal.ofReal_ne_top,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hE]
  rw [Set.inter_eq_left.mpr hsub]

theorem volume_from_normalized_box (m : ℝ) (hm : 0<m) (l : ι → ℝ)
    (E : Set (ι → ℝ)) (hE : MeasurableSet E) (hsub : E⊆intervalBox l (fun i => l i+m))
    (ε : ℝ≥0∞)
    (hprob : Measure.pi (fun i => scaledInterval (ENNReal.ofReal (1/m)) (l i) (l i+m)) E≤ε) :
    volume E ≤ (ENNReal.ofReal m)^(Fintype.card ι)*ε := by
  rw [normalized_box_apply m hm l E hE hsub] at hprob
  have hmprod : ENNReal.ofReal m * ENNReal.ofReal (1/m)=1 := by
    rw [← ENNReal.ofReal_mul hm.le]
    rw [mul_one_div_cancel hm.ne']
    exact ENNReal.ofReal_one
  calc
    volume E = 1*volume E := by simp
    _ = ((ENNReal.ofReal m)^(Fintype.card ι)*(ENNReal.ofReal (1/m))^(Fintype.card ι))*volume E := by
      rw [← mul_pow,hmprod,one_pow]
    _ = (ENNReal.ofReal m)^(Fintype.card ι)*((ENNReal.ofReal (1/m))^(Fintype.card ι)*volume E) := by rw [mul_assoc]
    _ ≤ (ENNReal.ofReal m)^(Fintype.card ι)*ε := mul_le_mul_right hprob _

#print axioms pi_scaled_interval_eq
#print axioms normalized_box_apply
#print axioms volume_from_normalized_box
end
end Vu.StubbornBoxNormalization
