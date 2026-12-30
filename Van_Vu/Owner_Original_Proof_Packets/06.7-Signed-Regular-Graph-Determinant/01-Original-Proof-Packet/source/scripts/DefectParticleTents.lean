import scripts.DefectCountingTents
import scripts.DefectGaussianShiftTests
import Mathlib.Tactic
noncomputable section
open Filter MeasureTheory BourgadeHuang BourgadeHuang.RationalBulk
open scoped BigOperators Topology CompactlySupported
namespace Vu.DefectParticleTents
open Vu.DefectCountingTents Vu.DefectGaussianShiftTests

def centered (j : ℕ) := compactTent 0 (radius j/4) (by have := radius_pos j;positivity)
def particleTest {N : ℕ} (f : ℝ →C_c ℝ) (x : Fin N → ℝ) :=
  clip (∑ i, f (x i))

theorem particleTest_cont {N : ℕ} (f : ℝ →C_c ℝ) :
    Continuous (particleTest (N:=N) f) := by
  exact (show Continuous clip by unfold clip;fun_prop).comp
    (continuous_finset_sum _ (fun i _ => f.continuous.comp (continuous_apply i)))

theorem actual_shift_comparison {N : ℕ} (hN : 0<N) {β : ℝ} (hβ : 0<β)
    (j : ℕ) (a : ℝ) (ha : 0<a) :
    (∫ x, particleTest (centered j) x ∂gaussianBetaMeasure β N) ≤
      a*Real.exp (β*(radius j)^2/2)+(1/(4*a))*
        (∫ x, (particleTest (off j) x)^2 ∂gaussianBetaMeasure β N) := by
  have heq (x : Fin N→ℝ) :
      particleTest (off j) (x + fun _=>radius j) = particleTest (centered j) x := by
    unfold particleTest
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change max 0 (1-|(x i+radius j)-radius j|/(radius j/4)) =
      max 0 (1-|x i-0|/(radius j/4))
    simp
  have h := shifted_test_young hN hβ (radius j) (particleTest (off j))
    (particleTest_cont _) (fun x=>by
      have h := clip_mem (∑ i, off j (x i))
      exact (abs_of_nonneg h.1).le.trans h.2) a ha
  simpa only [heq] using h

theorem detect_particle {N : ℕ} (x : Fin N→ℝ) (i : Fin N) (j : ℕ)
    (hx : |x i| ≤ radius j/8) : (1/2:ℝ) ≤ particleTest (centered j) x := by
  have hr := radius_pos j
  have hsum := Finset.single_le_sum (f:=fun k=>centered j (x k))
    (fun k _ => (tent_mem 0 (radius j/4) (x k) (by positivity)).1) (Finset.mem_univ i)
  have hi : (1/2:ℝ) ≤ centered j (x i) := by
    apply le_trans _ (le_max_right _ _)
    simp only [sub_zero]
    have hh : |x i|/(radius j/4) ≤ 1/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith
  exact (le_min (by norm_num) (hi.trans hsum)).trans (le_max_right _ _)

#print axioms actual_shift_comparison
#print axioms detect_particle
end Vu.DefectParticleTents
