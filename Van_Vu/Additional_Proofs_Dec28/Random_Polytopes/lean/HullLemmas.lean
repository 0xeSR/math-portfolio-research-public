import Mathlib

/-!
Two geometric steps from "A central limit theorem for the volume of random polytopes in convex bodies
of dimension three and four".

* `common_empty_cap`: the second statement of the lemma on empty caps, in the case where neither `x` nor `z`
  alone removes `y` from the outside of the hull.  A half-space is `{ℓ ≥ 0}` with `ℓ` affine; "empty" means `ℓ < 0` on `S`.
* `hull_split`, `volume_split`: the volume identity |conv(z, B, Y)| = |conv(B, Y)| + |conv(z, B)|.
-/

open Set MeasureTheory

namespace HullCLT

theorem common_empty_cap {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) (x y z : E)
    (H : ∀ l : E →ᵃ[ℝ] ℝ, (∀ p ∈ S, l p < 0) → 0 ≤ l y → 0 ≤ l x ∨ 0 ≤ l z)
    (h0 : ∃ l : E →ᵃ[ℝ] ℝ, (∀ p ∈ S, l p < 0) ∧ 0 ≤ l y ∧ l x < 0)
    (h1 : ∃ l : E →ᵃ[ℝ] ℝ, (∀ p ∈ S, l p < 0) ∧ 0 ≤ l y ∧ l z < 0) :
    ∃ l : E →ᵃ[ℝ] ℝ, (∀ p ∈ S, l p < 0) ∧ 0 ≤ l y ∧ 0 ≤ l x ∧ 0 ≤ l z := by
  obtain ⟨f, fS, fy, fx⟩ := h0
  obtain ⟨g, gS, gy, gz⟩ := h1
  have fz : 0 ≤ f z := (H f fS fy).resolve_left (not_le.mpr fx)
  have gx : 0 ≤ g x := (H g gS gy).resolve_right (not_le.mpr gz)
  have key : ∀ a b : ℝ, 0 < a → 0 ≤ b →
      (∀ p ∈ S, (a • f + b • g) p < 0) ∧ 0 ≤ (a • f + b • g) y := by
    intro a b ha hb
    constructor
    · intro p hp
      have h1 := mul_neg_of_pos_of_neg ha (fS p hp)
      have h2 := mul_nonpos_of_nonneg_of_nonpos hb (gS p hp).le
      simp only [smul_eq_mul, AffineMap.coe_add, AffineMap.coe_smul,
        Pi.add_apply, Pi.smul_apply]
      linarith
    · have h1 := mul_nonneg ha.le fy
      have h2 := mul_nonneg hb gy
      simp only [AffineMap.coe_add, AffineMap.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
  have ev : ∀ a b : ℝ, ∀ p, (a • f + b • g) p = a * f p + b * g p := by
    intro a b p
    simp [AffineMap.coe_add, AffineMap.coe_smul]
  obtain ⟨k1, k2⟩ := key (-(g z)) (f z) (by linarith) fz
  refine ⟨(-(g z)) • f + (f z) • g, k1, k2, ?_, ?_⟩
  · by_contra hc
    rw [not_le, ev] at hc
    set c := -(g z) * f x + f z * g x with hcdef
    have hpos : 0 < 2 * (g x + 1) := by linarith
    set e := -c / (2 * (g x + 1)) with he
    have epos : 0 < e := div_pos (by linarith) hpos
    have ee : e * (2 * (g x + 1)) = -c := div_mul_cancel₀ _ hpos.ne'
    obtain ⟨m1, m2⟩ := key (-(g z)) (f z + e) (by linarith) (by linarith)
    rcases H _ m1 m2 with h | h
    · rw [ev] at h
      nlinarith
    · rw [ev] at h
      nlinarith [mul_neg_of_pos_of_neg epos gz]
  · rw [ev]
    nlinarith

theorem hull_split {E : Type*} [AddCommGroup E] [Module ℝ E] (z : E) (B Y : Set E)
    (hY : ∀ y ∈ Y, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ z + t • (y - z) ∈ convexHull ℝ B) :
    convexHull ℝ (insert z (B ∪ Y)) = convexHull ℝ (insert z B) ∪ convexHull ℝ (B ∪ Y) := by
  apply Subset.antisymm
  swap
  · exact union_subset (convexHull_mono (insert_subset_insert subset_union_left))
      (convexHull_mono (subset_insert _ _))
  rcases (B ∪ Y).eq_empty_or_nonempty with he | hne
  · obtain ⟨hB, hY'⟩ := union_empty_iff.mp he
    subst hB; subst hY'
    simp
  -- the set of points whose segment to `z` meets the hull of `B` is convex
  have hC : Convex ℝ {q : E | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ z + t • (q - z) ∈ convexHull ℝ B} := by
    rintro q ⟨t, t0, t1, ht⟩ r ⟨s, s0, s1, hs⟩ a b ha hb hab
    have hT : 1 ≤ a / t + b / s := by
      have h1 : a ≤ a / t := by rw [le_div_iff₀ t0]; nlinarith
      have h2 : b ≤ b / s := by rw [le_div_iff₀ s0]; nlinarith
      linarith
    have hTp : 0 < a / t + b / s := by linarith
    refine ⟨1 / (a / t + b / s), by positivity, by rw [div_le_one hTp]; exact hT, ?_⟩
    have := (convex_convexHull ℝ B) ht hs (a := (a / t) / (a / t + b / s)) (b := (b / s) / (a / t + b / s))
      (by positivity) (by positivity) (by rw [← add_div]; exact div_self hTp.ne')
    convert this using 1
    set T := a / t + b / s with hTdef
    have e1 : (a / t / T) • (z + t • (q - z)) + (b / s / T) • (z + s • (r - z))
        = ((a / t + b / s) / T) • z + (1 / T) • ((a / t * t) • (q - z) + (b / s * s) • (r - z)) := by
      module
    rw [e1, ← hTdef, div_self hTp.ne', div_mul_cancel₀ _ t0.ne', div_mul_cancel₀ _ s0.ne']
    have e2 : a • q + b • r - z = a • (q - z) + b • (r - z) := by
      have : z = (a + b) • z := by rw [hab, one_smul]
      calc a • q + b • r - z = a • q + b • r - (a + b) • z := by rw [← this]
        _ = _ := by module
    rw [e2, one_smul]
  have hsub : convexHull ℝ (B ∪ Y) ⊆ {q : E | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ z + t • (q - z) ∈ convexHull ℝ B} := by
    apply convexHull_min _ hC
    rintro q (hq | hq)
    · exact ⟨1, one_pos, le_rfl, by simpa using subset_convexHull ℝ B hq⟩
    · exact hY q hq
  intro p hp
  rw [convexHull_insert hne, mem_convexJoin] at hp
  obtain ⟨z', hz', q, hq, hpq⟩ := hp
  rw [mem_singleton_iff] at hz'
  subst hz'
  obtain ⟨t, t0, t1, ht⟩ := hsub hq
  rw [segment_eq_image'] at hpq
  obtain ⟨u, ⟨u0, u1⟩, rfl⟩ := hpq
  by_cases hut : u ≤ t
  · left
    have hz : z' ∈ convexHull ℝ (insert z' B) := subset_convexHull ℝ _ (mem_insert _ _)
    have hb := convexHull_mono (subset_insert z' B) ht
    have := (convex_convexHull ℝ (insert z' B)) hz hb (a := 1 - u / t) (b := u / t)
      (by rw [sub_nonneg, div_le_one t0]; exact hut) (by positivity) (by ring)
    convert this using 1
    have : (1 - u / t) • z' + (u / t) • (z' + t • (q - z')) = z' + (u / t * t) • (q - z') := by module
    rw [this, div_mul_cancel₀ _ t0.ne']
  · right
    push_neg at hut
    have ht' : t < 1 := lt_of_lt_of_le hut u1
    have hb := convexHull_mono (subset_union_left (s := B) (t := Y)) ht
    have h1t : 0 < 1 - t := by linarith
    have := (convex_convexHull ℝ (B ∪ Y)) hb hq (a := (1 - u) / (1 - t)) (b := (u - t) / (1 - t))
      (div_nonneg (by linarith) h1t.le) (div_nonneg (by linarith) h1t.le) (by rw [← add_div]; rw [div_eq_one_iff_eq h1t.ne']; ring)
    convert this using 1
    have e : ((1 - u) / (1 - t)) • (z' + t • (q - z')) + ((u - t) / (1 - t)) • q
        = z' + (((1 - u) / (1 - t)) * t + (u - t) / (1 - t)) • (q - z')
          + (((1 - u) / (1 - t)) + (u - t) / (1 - t) - 1) • z' := by module
    have c1 : ((1 - u) / (1 - t)) * t + (u - t) / (1 - t) = u := by field_simp; ring
    have c2 : ((1 - u) / (1 - t)) + (u - t) / (1 - t) - 1 = 0 := by field_simp; ring
    rw [e, c1, c2, zero_smul, add_zero]

theorem volume_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (z : E) (B Y : Set E)
    (fB : B.Finite) (fY : Y.Finite) (l : E →ᵃ[ℝ] ℝ) (lB : ∀ b ∈ B, l b = 0) (lz : 0 < l z)
    (lY : ∀ y ∈ Y, l y ≤ 0)
    (hY : ∀ y ∈ Y, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ z + t • (y - z) ∈ convexHull ℝ B) :
    μ (convexHull ℝ (insert z (B ∪ Y))) = μ (convexHull ℝ (insert z B)) + μ (convexHull ℝ (B ∪ Y)) := by
  rw [hull_split z B Y hY]
  have m2 : MeasurableSet (convexHull ℝ (B ∪ Y)) := (fB.union fY).isClosed_convexHull.measurableSet
  apply measure_union₀ m2.nullMeasurableSet
  -- the two parts lie on different sides of the hyperplane `l = 0`
  have s1 : convexHull ℝ (insert z B) ⊆ {p | 0 ≤ l p} := by
    apply convexHull_min
    · rintro p (rfl | hp)
      · exact lz.le
      · exact (lB p hp).ge
    · exact (convex_Ici (0 : ℝ)).affine_preimage l
  have s2 : convexHull ℝ (B ∪ Y) ⊆ {p | l p ≤ 0} := by
    apply convexHull_min
    · rintro p (hp | hp)
      · exact (lB p hp).le
      · exact lY p hp
    · exact (convex_Iic (0 : ℝ)).affine_preimage l
  let A : AffineSubspace ℝ E := (affineSpan ℝ {(0 : ℝ)}).comap l
  have hA : A ≠ ⊤ := by
    intro h
    have : z ∈ A := by rw [h]; trivial
    simp only [A, AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton] at this
    exact lz.ne' this
  apply measure_mono_null _ (Measure.addHaar_affineSubspace μ A hA)
  rintro p ⟨h1, h2⟩
  have : l p = 0 := le_antisymm (s2 h2) (s1 h1)
  simp only [A, SetLike.mem_coe, AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton]
  exact this

end HullCLT

#print axioms HullCLT.common_empty_cap
#print axioms HullCLT.volume_split
