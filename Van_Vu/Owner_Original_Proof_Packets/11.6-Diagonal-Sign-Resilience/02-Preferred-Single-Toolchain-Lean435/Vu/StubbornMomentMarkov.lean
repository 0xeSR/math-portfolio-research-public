module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Vu.PortSupport

@[expose] public section

namespace Vu.StubbornMomentMarkov
open MeasureTheory Finset
open scoped ENNReal BigOperators
noncomputable section

theorem moment_markov {X : Type*} [MeasurableSpace X] (mu : Measure X)
    [IsFiniteMeasure mu] (f : X → ℝ) (v : ℕ) (a B : ℝ)
    (ha : 0<a) (_hB : 0≤B) (hf : ∀ x, 0≤f x)
    (hi : Integrable (fun x => (f x)^v) mu)
    (hM : (∫ x, (f x)^v ∂mu) ≤ a^v*B) :
    mu {x | a ≤ f x} ≤ ENNReal.ofReal B := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => pow_nonneg (hf x) v)) hi (a^v)
  have hpos : 0<a^v := by positivity
  have hr : mu.real {x | a^v ≤ (f x)^v} ≤ B := by
    have h := hm.trans hM
    exact (mul_le_mul_iff_of_pos_left hpos).mp h
  have hh : mu {x | a^v ≤ (f x)^v} ≠ ⊤ := measure_ne_top _ _
  calc
    _ ≤ mu {x | a^v ≤ (f x)^v} := by
      apply measure_mono
      intro x hx
      exact pow_le_pow_left₀ ha.le hx _
    _ = ENNReal.ofReal (mu.real {x | a^v ≤ (f x)^v}) := by
      rw [Measure.real,ENNReal.ofReal_toReal hh]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hr

theorem finite_event_union {X ι : Type*} [MeasurableSpace X]
    (mu : Measure X) (S : Finset ι) (E : ι → Set X) (B : ℝ)
    (_hB : 0≤B) (hE : ∀ i ∈ S, mu (E i) ≤ ENNReal.ofReal B) :
    mu (⋃ i ∈ S, E i) ≤ ENNReal.ofReal ((S.card:ℝ)*B) := by
  calc
    _ ≤ ∑ i ∈ S, mu (E i) := measure_biUnion_finset_le S E
    _ ≤ ∑ _i ∈ S, ENNReal.ofReal B := Finset.sum_le_sum hE
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp

theorem event_split {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (A B C : Set X) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hs : A⊆B∪C) (hB : mu B ≤ ENNReal.ofReal a) (hC : mu C ≤ ENNReal.ofReal b) :
    mu A ≤ ENNReal.ofReal (a+b) := by
  calc
    _ ≤ mu (B∪C) := measure_mono hs
    _ ≤ mu B + mu C := measure_union_le _ _
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal b := add_le_add hB hC
    _ = _ := (ENNReal.ofReal_add ha hb).symm

#print axioms moment_markov
#print axioms finite_event_union
#print axioms event_split
end
end Vu.StubbornMomentMarkov
