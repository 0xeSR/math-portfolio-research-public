import Mathlib

/-!
# Finitely many contact vectors force bounded holes

`S` is a set of centres in a finite-dimensional Euclidean space `V`.  A centre `x` is *held* by a finite set `D`
of vectors if the vectors `d ∈ D` with `x + d ∈ S` do not all lie in one closed half-space `⟪d, n⟫ ≤ 0`, `n ≠ 0`.
(For a packing of equal balls whose contact vectors all lie in `D`, this is the usual notion of local jamming:
no single ball can move while the others stay fixed.  Strict jamming implies it.)

`holes_bounded`: for every finite `D` there is one radius `r`, depending only on `D`, such that for *every* closed
nonempty `S` with all centres held by `D`, every point of space is within distance `r` of a centre.
-/

open scoped RealInnerProductSpace

namespace FiniteDirections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `A` is not contained in a closed half-space. -/
def Spanning (A : Finset V) : Prop := ∀ n : V, n ≠ 0 → ∃ d ∈ A, 0 < ⟪d, n⟫

/-- every centre of `S` is held by contact vectors from `D` -/
def Held (D : Finset V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ n : V, n ≠ 0 → ∃ d ∈ D, x + d ∈ S ∧ 0 < ⟪d, n⟫

/-- An empty ball of radius `ρ` about `p` with `x` on its boundary: a neighbour `x + d` outside it has
small inner product with the direction from `x` to `p`. -/
lemma tangent {x p d : V} (h : ‖x - p‖ ≤ ‖x + d - p‖) : 2 * ⟪d, p - x⟫ ≤ ‖d‖ ^ 2 := by
  have h1 : ‖x - p‖ ^ 2 ≤ ‖x + d - p‖ ^ 2 := by gcongr
  have h2 : x + d - p = d - (p - x) := by abel
  have h3 : ‖x - p‖ = ‖p - x‖ := norm_sub_rev _ _
  rw [h2, h3] at h1
  have h4 := norm_sub_sq_real d (p - x)
  linarith

/-- a spanning finite set has a uniform margin on unit vectors -/
lemma margin (A : Finset V) (hA : Spanning A) :
    ∃ ε > 0, ∀ n : V, ‖n‖ = 1 → ∃ d ∈ A, ε ≤ ⟪d, n⟫ := by
  classical
  rcases (Metric.sphere (0 : V) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun n hn => ?_⟩
    have : n ∈ Metric.sphere (0 : V) 1 := by simpa using hn
    rw [he] at this; exact this.elim
  · obtain ⟨n0, hn0⟩ := hne
    have hn0' : n0 ≠ 0 := by
      rintro rfl; simp at hn0
    obtain ⟨d0, hd0, -⟩ := hA n0 hn0'
    have hAne : A.Nonempty := ⟨d0, hd0⟩
    let g : V → ℝ := fun n => A.sup' hAne fun d => ⟪d, n⟫
    have hg : Continuous g := by
      refine Continuous.finset_sup'_apply hAne fun d _ => ?_
      exact continuous_const.inner continuous_id
    obtain ⟨m, hm, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn ⟨n0, hn0⟩ hg.continuousOn
    have hm1 : ‖m‖ = 1 := by simpa using hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm1
    obtain ⟨d, hd, hpos⟩ := hA m hm0
    refine ⟨g m, lt_of_lt_of_le hpos (Finset.le_sup' (fun d => ⟪d, m⟫) hd), fun n hn => ?_⟩
    have : g m ≤ g n := hmin (by simpa using hn)
    obtain ⟨e, he, hee⟩ := Finset.exists_mem_eq_sup' hAne fun d => ⟪d, n⟫
    exact ⟨e, he, by rw [← hee]; exact this⟩

/-- one margin for all spanning subsets of `D` -/
lemma uniform_margin (D : Finset V) :
    ∃ ε > 0, ∀ A ⊆ D, Spanning A → ∀ n : V, ‖n‖ = 1 → ∃ d ∈ A, ε ≤ ⟪d, n⟫ := by
  classical
  have key : ∀ F : Finset (Finset V), ∃ ε > 0, ∀ A ∈ F, Spanning A → ∀ n : V, ‖n‖ = 1 → ∃ d ∈ A, ε ≤ ⟪d, n⟫ := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert B F _ ih =>
      obtain ⟨ε, hε, h⟩ := ih
      by_cases hB : Spanning B
      · obtain ⟨δ, hδ, h'⟩ := margin B hB
        refine ⟨min ε δ, lt_min hε hδ, fun A hA hs n hn => ?_⟩
        rcases Finset.mem_insert.mp hA with rfl | hA
        · obtain ⟨d, hd, hle⟩ := h' n hn; exact ⟨d, hd, (min_le_right _ _).trans hle⟩
        · obtain ⟨d, hd, hle⟩ := h A hA hs n hn; exact ⟨d, hd, (min_le_left _ _).trans hle⟩
      · refine ⟨ε, hε, fun A hA hs n hn => ?_⟩
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact absurd hs hB
        · exact h A hA hs n hn
  obtain ⟨ε, hε, h⟩ := key D.powerset
  exact ⟨ε, hε, fun A hA => h A (Finset.mem_powerset.mpr hA)⟩

/-- **Holes are bounded**, uniformly over all packings with contact vectors in `D`. -/
theorem holes_bounded (D : Finset V) :
    ∃ r : ℝ, ∀ S : Set V, IsClosed S → S.Nonempty → Held D S → ∀ p : V, ∃ x ∈ S, ‖x - p‖ ≤ r := by
  classical
  obtain ⟨ε, hε, h⟩ := uniform_margin D
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ d ∈ D, ‖d‖ ^ 2 ≤ M :=
    ⟨∑ d ∈ D, ‖d‖ ^ 2, fun d hd => Finset.single_le_sum (f := fun d => ‖d‖ ^ 2) (fun _ _ => by positivity) hd⟩
  refine ⟨max 0 (M / (2 * ε)), fun S hS hne hheld p => ?_⟩
  obtain ⟨x, hx, hmin⟩ := hS.exists_infDist_eq_dist hne p
  have hnear : ∀ y ∈ S, ‖x - p‖ ≤ ‖y - p‖ := by
    intro y hy
    have := Metric.infDist_le_dist_of_mem (x := p) hy
    rw [hmin, dist_comm, dist_eq_norm, dist_comm, dist_eq_norm] at this
    exact this
  refine ⟨x, hx, ?_⟩
  by_cases h0 : p - x = 0
  · have : x - p = 0 := by rw [← neg_sub, h0, neg_zero]
    rw [this, norm_zero]; exact le_max_left _ _
  · have hpos : 0 < ‖p - x‖ := norm_pos_iff.mpr h0
    let A := D.filter fun d => x + d ∈ S
    have hA : Spanning A := by
      intro n hn
      obtain ⟨d, hd, hdS, hdn⟩ := hheld x hx n hn
      exact ⟨d, Finset.mem_filter.mpr ⟨hd, hdS⟩, hdn⟩
    obtain ⟨d, hd, hle⟩ := h A (Finset.filter_subset _ _) hA (‖p - x‖⁻¹ • (p - x))
      (by rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hpos.ne')
    obtain ⟨hdD, hdS⟩ := Finset.mem_filter.mp hd
    rw [inner_smul_right] at hle
    have h1 : ε * ‖p - x‖ ≤ ⟪d, p - x⟫ := by
      have := mul_le_mul_of_nonneg_right hle hpos.le
      rwa [mul_comm ‖p - x‖⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
    have h2 := tangent (hnear _ hdS)
    have h3 := hM d hdD
    refine le_max_of_le_right ?_
    rw [norm_sub_rev, le_div_iff₀ (by positivity)]
    nlinarith

end FiniteDirections

#print axioms FiniteDirections.holes_bounded
