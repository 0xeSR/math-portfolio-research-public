import Mathlib

/-! # The areas of the patches (Pegden–Smart, arXiv 1708.09432; manuscripts `sandpile_square`, `sandpile_powers_of_three`)

A node of the tree of circles is given by the curvatures `(D; c₁, c₂, c₃)` of a circle and of its three parents.  Its
children are `(2(c_i + c_j + D) - c_k; c_i, c_j, D)`.  The root is `(1; 1, 0, 0)`.  The patch of a node of depth `d`
has the area `D / (42 · 9^d)`, there are four copies of the tree, and the central patch has the area `2/7`.
We check that the areas add up to one, so that the patches fill the square. -/

open Filter Topology

namespace SandpileAreas

/-- curvatures of a circle and of its parents -/
structure Node where
  D : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ

def children (x : Node) : List Node :=
  [⟨2 * (x.c1 + x.c2 + x.D) - x.c3, x.c1, x.c2, x.D⟩,
   ⟨2 * (x.c2 + x.c3 + x.D) - x.c1, x.c2, x.c3, x.D⟩,
   ⟨2 * (x.c3 + x.c1 + x.D) - x.c2, x.c3, x.c1, x.D⟩]

/-- the nodes of depth `d` -/
def level : ℕ → List Node
  | 0 => [⟨1, 1, 0, 0⟩]
  | d + 1 => (level d).flatMap children

/-- sum of the curvatures at depth `d` -/
def C (d : ℕ) : ℝ := ((level d).map Node.D).sum
/-- sum of the curvatures of the parents at depth `d` -/
def Q (d : ℕ) : ℝ := ((level d).map fun x => x.c1 + x.c2 + x.c3).sum

lemma number (d : ℕ) : (level d).length = 3 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [level, List.length_flatMap, pow_succ, ← ih]
    generalize level d = l
    induction l with
    | nil => rfl
    | cons a l ih2 => simp [children]; ring

lemma step (d : ℕ) : C (d + 1) = 6 * C d + 3 * Q d ∧ Q (d + 1) = 3 * C d + 2 * Q d := by
  unfold C Q
  rw [level]
  generalize level d = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [ih.1, ih.2]
    constructor <;> simp [children] <;> ring

lemma bounds (d : ℕ) : 0 ≤ Q d ∧ Q d ≤ C d ∧ (21 * C d + 9 * Q d) / 4 ≤ 15 / 2 * (39 / 5) ^ d := by
  induction d with
  | zero => norm_num [C, Q, level]
  | succ d ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨e1, e2⟩ := step d
    refine ⟨by rw [e2]; linarith, by rw [e1, e2]; linarith, ?_⟩
    rw [e1, e2, pow_succ]; nlinarith

lemma partial_sum (N : ℕ) :
    ∑ d ∈ Finset.range N, C d / 9 ^ d = 15 / 2 - ((21 * C N + 9 * Q N) / 4) / 9 ^ N := by
  induction N with
  | zero => norm_num [C, Q, level]
  | succ N ih =>
    obtain ⟨e1, e2⟩ := step N
    rw [Finset.sum_range_succ, ih, e1, e2, pow_succ]; field_simp; ring

/-- **The areas add up to one.** -/
theorem total_area : HasSum (fun d : ℕ => 4 * (C d / (42 * 9 ^ d))) (1 - 2 / 7) := by
  have hnn : ∀ d, 0 ≤ C d / 9 ^ d := fun d => by
    have := bounds d; have : 0 ≤ C d := by linarith
    positivity
  have h1 : HasSum (fun d : ℕ => C d / 9 ^ d) (15 / 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    simp only [partial_sum]
    have h2 : Tendsto (fun N : ℕ => ((21 * C N + 9 * Q N) / 4) / 9 ^ N) atTop (𝓝 0) := by
      have h3 : Tendsto (fun N : ℕ => 15 / 2 * ((39 / 5 / 9 : ℝ)) ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (39 / 5 / 9 : ℝ)) (by norm_num) (by norm_num)).const_mul (15 / 2)
      refine squeeze_zero (fun N => ?_) (fun N => ?_) h3
      · have := bounds N; have : 0 ≤ 21 * C N + 9 * Q N := by linarith
        positivity
      · rw [div_pow, ← mul_div_assoc]
        gcongr
        exact (bounds N).2.2
    simpa using h2.const_sub (15 / 2)
  have h2 := h1.mul_left (4 / 42)
  convert h2 using 1
  · funext d; field_simp
  · norm_num

end SandpileAreas
#print axioms SandpileAreas.number
#print axioms SandpileAreas.total_area
