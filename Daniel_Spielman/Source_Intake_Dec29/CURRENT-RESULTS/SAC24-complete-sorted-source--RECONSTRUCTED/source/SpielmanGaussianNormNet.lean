module
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Nat.Find
@[expose] public section

namespace GaussianNorm
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E]

/-- A half-net in the unit ball, with at most five to the dimension many points.
The packing bound is Mathlib's existing Besicovitch volume argument. -/
theorem exists_half_net [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ s : Finset E, s.card ≤ 5 ^ Module.finrank ℝ E ∧
      (∀ y ∈ s, ‖y‖ ≤ 1) ∧
      (∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ s, ‖x-y‖ ≤ 1/2) := by
  classical
  let P : ℕ → Prop := fun k => ∃ s : Finset E, s.card = k ∧
    (∀ c ∈ s, ‖c‖ ≤ 2) ∧ (∀ c ∈ s, ∀ d ∈ s, c ≠ d → 1 ≤ ‖c-d‖)
  let B := 5 ^ Module.finrank ℝ E
  have hP0 : P 0 := ⟨∅, by simp, by simp, by simp⟩
  obtain ⟨s, hs, hsball, hssep⟩ := Nat.findGreatest_spec (P := P)
    (n := B) (m := 0) (Nat.zero_le _) hP0
  have hsB : s.card ≤ B := Besicovitch.card_le_of_separated s hsball hssep
  have hcover (x : E) (hx : ‖x‖ ≤ 2) : ∃ y ∈ s, ‖x-y‖ ≤ 1 := by
    by_contra! h
    have hxnot : x ∉ s := by
      intro hx'
      have := h x hx'
      norm_num at this
    let t := insert x s
    have htball (c : E) (hc : c ∈ t) : ‖c‖ ≤ 2 := by
      rcases mem_insert.mp hc with rfl | hc
      · exact hx
      · exact hsball c hc
    have htsep (c : E) (hc : c ∈ t) (d : E) (hd : d ∈ t) (hcd : c ≠ d) :
        1 ≤ ‖c-d‖ := by
      change c ∈ insert x s at hc
      change d ∈ insert x s at hd
      rcases mem_insert.mp hc with hcx | hc'
      · subst c
        rcases mem_insert.mp hd with hdx | hd'
        · exact (hcd hdx.symm).elim
        · exact (h d hd').le
      · rcases mem_insert.mp hd with hdx | hd'
        · subst d
          rw [norm_sub_rev]
          exact (h c hc').le
        · exact hssep c hc' d hd' hcd
    have htB : t.card ≤ B := Besicovitch.card_le_of_separated t htball htsep
    have htP : P t.card := ⟨t, rfl, htball, htsep⟩
    have hmax := Nat.le_findGreatest (P := P) htB htP
    have hcard : t.card = s.card+1 := card_insert_of_notMem hxnot
    omega
  refine ⟨s.image (fun y => (1/2 : ℝ) • y), card_image_le.trans hsB, ?_, ?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [hsball z hz]
  · intro x hx
    have hx2 : ‖(2:ℝ) • x‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    obtain ⟨z,hz,hdist⟩ := hcover ((2:ℝ) • x) hx2
    refine ⟨(1/2:ℝ) • z, mem_image.mpr ⟨z,hz,rfl⟩, ?_⟩
    have heq : x - (1/2:ℝ) • z = (1/2:ℝ) • ((2:ℝ) • x-z) := by
      rw [smul_sub,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]
    rw [heq,norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith

/-- A half-net controls the norm of a vector by its scalar projections. -/
theorem vector_net_bound [InnerProductSpace ℝ E] (s : Finset E)
    (hcover : ∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ s, ‖x-y‖ ≤ 1/2)
    (w : E) {K : ℝ} (hK : 0 ≤ K) (hproj : ∀ y ∈ s, |⟪y,w⟫_ℝ| ≤ K) :
    ‖w‖ ≤ 2*K := by
  by_cases hw : w = 0
  · simpa [hw] using (show 0 ≤ 2*K by positivity)
  let u := ‖w‖⁻¹ • w
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hu : ‖u‖ = 1 := by
    simp [u,norm_smul,inv_mul_cancel₀ hwp.ne']
  have hui : ⟪u,w⟫_ℝ = ‖w‖ := by
    change ⟪‖w‖⁻¹ • w,w⟫_ℝ = ‖w‖
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  obtain ⟨y,hy,huy⟩ := hcover u hu.le
  have he : ⟪u-y,w⟫_ℝ ≤ ‖u-y‖*‖w‖ := real_inner_le_norm _ _
  have he' : ⟪u-y,w⟫_ℝ ≤ (1/2)*‖w‖ :=
    he.trans (mul_le_mul_of_nonneg_right huy (norm_nonneg _))
  rw [inner_sub_left,hui] at he'
  have hyy := (le_abs_self ⟪y,w⟫_ℝ).trans (hproj y hy)
  linarith

/-- Bilinear scalars on two half-nets bound the operator norm, with factor four.
No assumption about a Gaussian model is needed here. -/
theorem operator_net_bound [InnerProductSpace ℝ E] (s : Finset E)
    (hcover : ∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ s, ‖x-y‖ ≤ 1/2)
    (T : E →L[ℝ] E) {K : ℝ} (hK : 0 ≤ K)
    (hproj : ∀ x ∈ s, ∀ y ∈ s, |⟪y,T x⟫_ℝ| ≤ K) :
    ‖T‖ ≤ 4*K := by
  have hnet (x : E) (hx : x ∈ s) : ‖T x‖ ≤ 2*K :=
    vector_net_bound s hcover (T x) hK (hproj x hx)
  have hT : ‖T‖ ≤ 2*K + ‖T‖/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hcover x hx.le
    have hdiff : ‖T (x-y)‖ ≤ ‖T‖/2 := by
      calc
        ‖T (x-y)‖ ≤ ‖T‖ * ‖x-y‖ := T.le_opNorm _
        _ ≤ ‖T‖ * (1/2) := mul_le_mul_of_nonneg_left hxy (norm_nonneg _)
        _ = _ := by ring
    have hn := norm_add_le (T y) (T (x-y))
    rw [← map_add,show y+(x-y)=x by abel] at hn
    linarith [hnet y hy]
  linarith

end GaussianNorm
end

