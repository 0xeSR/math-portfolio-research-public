import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
open scoped BigOperators
open Metric Set MeasureTheory
namespace Chew89
abbrev E := EuclideanSpace ℝ (Fin 2)

lemma disk_area (x : E) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r^2 * Real.pi := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le]

lemma disk_finite (x : E) (r : ℝ) : volume (ball x r) ≠ ⊤ := by
  rw [EuclideanSpace.volume_ball_fin_two]
  finiteness

/-- Exact annular packing bound at the improved Chew constant. -/
theorem no_89_centers (R : ℝ) (hR : 0 < R) (o : E) (c : Fin 89 → E)
    (hin : ∀ i, 3*R/4 ≤ dist (c i) o)
    (hout : ∀ i, dist (c i) o ≤ 5*R/3)
    (hsep : ∀ i j, i ≠ j → 3*R/8 ≤ dist (c i) (c j)) : False := by
  classical
  let U : Set E := ⋃ i ∈ (Finset.univ : Finset (Fin 89)), ball (c i) (3*R/16)
  let B := ball o (9*R/16)
  let A := ball o (5*R/3+3*R/16)
  have hdisj : (↑(Finset.univ : Finset (Fin 89)) : Set (Fin 89)).PairwiseDisjoint
      (fun i => ball (c i) (3*R/16)) := by
    intro i _ j _ hij
    apply ball_disjoint_ball
    linarith [hsep i j hij]
  have hU : volume.real U = 89*((3*R/16)^2*Real.pi) := by
    unfold U
    rw [measureReal_biUnion_finset hdisj (fun _ _ => isOpen_ball.measurableSet)
      (fun i _ => disk_finite (c i) _)]
    simp_rw [disk_area _ (by linarith : 0 ≤ 3*R/16)]
    simp
  have hUA : U ⊆ A := by
    intro z hz
    simp only [U, Finset.mem_univ, iUnion_true, mem_iUnion, mem_ball] at hz
    obtain ⟨i,hi⟩ := hz
    change dist z o < _
    linarith [dist_triangle z (c i) o, hout i]
  have hBA : B ⊆ A := by
    intro z hz
    change dist z o < _ at hz ⊢
    linarith
  have hUB : Disjoint U B := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hb
    simp only [U, Finset.mem_univ, iUnion_true, mem_iUnion, mem_ball] at hz
    obtain ⟨i,hi⟩ := hz
    change dist z o < 9*R/16 at hb
    linarith [dist_triangle (c i) z o, dist_comm (c i) z, hin i]
  have hBfin : volume B ≠ ⊤ := disk_finite o _
  have hAfin : volume A ≠ ⊤ := disk_finite o _
  have hUfin : volume U ≠ ⊤ := measure_ne_top_of_subset hUA hAfin
  have hBm : MeasurableSet B := isOpen_ball.measurableSet
  have hUm : MeasurableSet U := by
    unfold U
    exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun _ _ => isOpen_ball.measurableSet)
  have hu := measureReal_union_add_inter hBm hUfin hBfin
  rw [hUB.inter_eq, measureReal_empty, add_zero] at hu
  have ha := measureReal_mono (μ := volume) (union_subset hUA hBA) hAfin
  rw [hu, hU, show volume.real B = (9*R/16)^2*Real.pi from disk_area o (by linarith),
    show volume.real A = (5*R/3+3*R/16)^2*Real.pi from disk_area o (by linarith)] at ha
  have hpos : 0 < R^2*Real.pi := mul_pos (sq_pos_of_pos hR) Real.pi_pos
  nlinarith only [ha,hpos]

/-- Exact stronger estimate from the nonobtuse angle in the source Lemma 4. -/
theorem improved_displacement (R x y r : ℝ) (hR : 0 < R) (hx : 3*R/4 < x)
    (hy : 0 ≤ y) (hr : 0 ≤ r) (hrR : r ≤ R) (hangle : x^2+y^2 ≤ r^2) :
    y < 2*R/3 := by
  have hx2 : (3*R/4)^2 < x^2 := by
    exact (sq_lt_sq₀ (by linarith) (by linarith)).2 hx
  have hr2 : r^2 ≤ R^2 := (sq_le_sq₀ hr hR.le).2 hrR
  by_contra! hy'
  have hy2 : (2*R/3)^2 ≤ y^2 := (sq_le_sq₀ (by linarith) hy).2 hy'
  nlinarith only [hx2,hr2,hy2,hangle,sq_pos_of_pos hR]

#print axioms no_89_centers
#print axioms improved_displacement
end Chew89
