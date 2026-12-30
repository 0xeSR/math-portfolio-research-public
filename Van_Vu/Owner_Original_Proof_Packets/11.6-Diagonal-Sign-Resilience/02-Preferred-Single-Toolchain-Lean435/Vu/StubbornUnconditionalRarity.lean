module

public import Vu.StubbornOccupiedRarity
public import Vu.StubbornEventualFarTail

@[expose] public section

/-! The actual signed even-moment far tail discharges the final analytic
hypothesis of occupied-box rarity. No externally assumed estimate. -/
namespace Vu.StubbornUnconditionalRarity
open Vu.StubbornOccupiedRarity Vu.StubbornEventualFarTail
open Vu.StubbornBoxRarity Vu.StubbornActualFarTail
open Vu.StubbornFiniteNet Vu.StubbornFiniteNetCount Vu.StubbornBoxes
open Vu.StubbornBoxNormalization Vu.StubbornScaleConstants Vu.StubbornIntegerNetCount
open MeasureTheory Finset
open scoped ENNReal
noncomputable section

theorem uniformFarTail (c cstar : ℝ) (hc : 0<c) (hcstar : 0<cstar) :
    UniformFarTail c cstar := by
  intro K
  obtain ⟨n0, hn0⟩ := eventual_uniform_far_tail K c cstar hc hcstar
  refine ⟨n0, ?_⟩
  intro n hn N hN hNlo hNhi l u hwidth t
  obtain ⟨k,hk,heven,hkbound⟩ := hn0 n hn
  have ht := (hkbound N (-t) l u hNlo hNhi hwidth).2
  have heq : 2/(N*Real.sqrt (n:ℝ)) = 1/(N*(Real.sqrt (n:ℝ)/2)) := by
    rw [← mul_div_assoc N (Real.sqrt (n:ℝ)) 2, div_div_eq_mul_div, one_mul]
  rw [farEvent, heq]
  exact ht

/-- Actual normalized-box rarity, uniformly in all eligible scales and all
occupied rounding-net boxes, with every desired real exponential rate M. -/
theorem eventual_occupied_box_rare_unconditional (ν δ : ℝ) (hν : 0<ν) (hν1 : ν≤1)
    (hδ : 0<δ) (hδ1 : δ≤1) (M : ℝ) :
    ∃ n0 : ℕ, ∀ n≥n0, ∀ T : ℝ, 0<T → cutoff n≤T → T≤2*ν/Real.sqrt n →
      ∀ L : ℝ, ∀ q∈(finiteNet n (Real.sqrt n) T ν L ⌊δ*(n:ℝ)⌋₊).image (boxIndex (netWidth ν T)),
        Measure.pi (fun i => scaledInterval (ENNReal.ofReal (1/(netWidth ν T:ℝ)))
          (boxLo (netWidth ν T) q i) (boxLo (netWidth ν T) q i+netWidth ν T))
          (Vu.StubbornIntegerNetCount.boxDensityEvent (netWidth ν T) q (centerSet n T) (Real.sqrt n) (densityThreshold ν δ*T/Real.sqrt n)) ≤
          ENNReal.ofReal (Real.exp (-M*n)) :=
  eventual_occupied_box_rare ν δ hν hν1 hδ hδ1
    (uniformFarTail (ν/16) (1/(2*ν)) (by positivity) (by positivity)) M

#print axioms uniformFarTail
#print axioms eventual_occupied_box_rare_unconditional
end
end Vu.StubbornUnconditionalRarity
