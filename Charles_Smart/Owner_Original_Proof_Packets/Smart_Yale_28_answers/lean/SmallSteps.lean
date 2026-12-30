import Mathlib

/-! # Oscillations at small scales (Armstrong–Smart, arXiv 0906.2871, Open Problem 7.5)

The necessary condition in the manuscript `two_short_answers`: if a solution of the finite difference infinity Laplace
equation `-Δ^ε_∞ u = f` has a modulus of continuity on all scales, then so has `f`, away from the boundary.  So a running
payoff with fast oscillations creates oscillations of the value function on small scales. -/

open Metric Set

namespace SmallSteps
variable {E : Type*} [NormedAddCommGroup E]

/-- the length `ρ_ε(x, y)` of a step -/
noncomputable def ρ (Ω : Set E) (ε : ℝ) (x y : E) : ℝ :=
  open Classical in if x ∈ Ω ∧ y ∈ Ω then ε else dist x y

/-- `S⁺_ε u (x)`, the supremum of `(u y - u x) / ρ_ε(x, y)` over `y` in the closure of `Ω` with `|x - y| ≤ ε` -/
noncomputable def Sp (Ω : Set E) (ε : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  ⨆ y : {y : E // y ∈ closure Ω ∧ dist x y ≤ ε}, (u y - u x) / ρ Ω ε x y

/-- `S⁻_ε u = S⁺_ε (-u)` -/
noncomputable def Sm (Ω : Set E) (ε : ℝ) (u : E → ℝ) (x : E) : ℝ := Sp Ω ε (fun y => -u y) x

/-- the finite difference infinity Laplacian `-Δ^ε_∞ u` -/
noncomputable def negLap (Ω : Set E) (ε : ℝ) (u : E → ℝ) (x : E) : ℝ := (Sm Ω ε u x - Sp Ω ε u x) / ε

lemma Sp_le {Ω : Set E} {ε : ℝ} (hε : 0 < ε) {u : E → ℝ} {M : ℝ} (hM : ∀ z, |u z| ≤ M) {x y : E} {w : ℝ}
    (hx : closedBall x ε ⊆ Ω) (hy : closedBall y ε ⊆ Ω)
    (hw : ∀ a ∈ Ω, ∀ b ∈ Ω, dist a b = dist x y → |u a - u b| ≤ w) :
    Sp Ω ε u x ≤ Sp Ω ε u y + 2 * w / ε := by
  have hxΩ : x ∈ Ω := hx (mem_closedBall_self hε.le)
  have hyΩ : y ∈ Ω := hy (mem_closedBall_self hε.le)
  have : Nonempty {z : E // z ∈ closure Ω ∧ dist x z ≤ ε} := ⟨⟨x, subset_closure hxΩ, by simpa using hε.le⟩⟩
  refine ciSup_le fun ⟨z, _, hz⟩ => ?_
  have hzΩ : z ∈ Ω := hx (by rwa [mem_closedBall, dist_comm])
  set z' := z + (y - x) with hz'
  have hd : dist y z' = dist x z := by
    rw [dist_eq_norm, dist_eq_norm, hz']; congr 1; abel
  have hz'Ω : z' ∈ Ω := hy (by rw [mem_closedBall, dist_comm, hd]; exact hz)
  have hbdd : BddAbove (range fun y' : {y' : E // y' ∈ closure Ω ∧ dist y y' ≤ ε} => (u y' - u y) / ρ Ω ε y y') := by
    refine ⟨2 * M / ε, ?_⟩
    rintro _ ⟨⟨a, _, ha⟩, rfl⟩
    have haΩ : a ∈ Ω := hy (by rwa [mem_closedBall, dist_comm])
    simp only [ρ, hyΩ, haΩ, and_self, ite_true]
    gcongr
    linarith [(abs_le.1 (hM a)).2, (abs_le.1 (hM y)).1]
  have hρ1 : ρ Ω ε y z' = ε := by simp only [ρ, hyΩ, hz'Ω, and_self, ite_true]
  have hρ2 : ρ Ω ε x z = ε := by simp only [ρ, hxΩ, hzΩ, and_self, ite_true]
  have h1 : (u z' - u y) / ρ Ω ε y z' ≤ Sp Ω ε u y :=
    le_ciSup hbdd ⟨z', subset_closure hz'Ω, by rw [hd]; exact hz⟩
  rw [hρ1] at h1
  show (u z - u x) / ρ Ω ε x z ≤ _
  rw [hρ2]
  have h2 := (abs_le.1 (hw z hzΩ z' hz'Ω (by
    rw [dist_eq_norm, dist_eq_norm, hz']; congr 1; abel))).2
  have h3 := (abs_le.1 (hw x hxΩ y hyΩ rfl)).1
  calc (u z - u x) / ε ≤ (u z' - u y + 2 * w) / ε := by gcongr; linarith
    _ = (u z' - u y) / ε + 2 * w / ε := by ring
    _ ≤ _ := by linarith

/-- **Proposition.**  Let `-Δ^ε_∞ u = f` at `x` and `y`, whose distance from the boundary is larger than `ε`, and let
`|u a - u b| ≤ w` for all `a, b` with `|a - b| = |x - y|`.  Then `ε² |f x - f y| ≤ 4 w`. -/
theorem payoff_modulus {Ω : Set E} {ε : ℝ} (hε : 0 < ε) {u f : E → ℝ} {M : ℝ} (hM : ∀ z, |u z| ≤ M) {x y : E} {w : ℝ}
    (hx : closedBall x ε ⊆ Ω) (hy : closedBall y ε ⊆ Ω)
    (hfx : negLap Ω ε u x = f x) (hfy : negLap Ω ε u y = f y)
    (hw : ∀ a ∈ Ω, ∀ b ∈ Ω, dist a b = dist x y → |u a - u b| ≤ w) :
    ε ^ 2 * |f x - f y| ≤ 4 * w := by
  have hM' : ∀ z, |(fun y => -u y) z| ≤ M := fun z => by simpa using hM z
  have hw1 : ∀ a ∈ Ω, ∀ b ∈ Ω, dist a b = dist y x → |u a - u b| ≤ w := fun a ha b hb h =>
    hw a ha b hb (by rw [h, dist_comm])
  have hw2 : ∀ a ∈ Ω, ∀ b ∈ Ω, dist a b = dist x y → |(fun y => -u y) a - (fun y => -u y) b| ≤ w :=
    fun a ha b hb h => by
      have := hw a ha b hb h
      rwa [show -u a - -u b = -(u a - u b) by ring, abs_neg]
  have hw3 : ∀ a ∈ Ω, ∀ b ∈ Ω, dist a b = dist y x → |(fun y => -u y) a - (fun y => -u y) b| ≤ w :=
    fun a ha b hb h => hw2 a ha b hb (by rw [h, dist_comm])
  have p1 := Sp_le hε hM hx hy hw
  have p2 := Sp_le hε hM hy hx hw1
  have p3 := Sp_le hε hM' hx hy hw2
  have p4 := Sp_le hε hM' hy hx hw3
  have hkey : |f x - f y| ≤ (4 * w / ε) / ε := by
    rw [← hfx, ← hfy, negLap, negLap, ← sub_div, abs_div, abs_of_pos hε]
    gcongr
    rw [abs_le]
    unfold Sm
    have : 4 * w / ε = 2 * w / ε + 2 * w / ε := by ring
    constructor <;> linarith
  calc ε ^ 2 * |f x - f y| ≤ ε ^ 2 * ((4 * w / ε) / ε) := by gcongr
    _ = 4 * w := by field_simp

end SmallSteps
#print axioms SmallSteps.payoff_modulus
