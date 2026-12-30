import SpielmanGSWDirectionGeneral
import Mathlib.Tactic
open Finset Submodule
open scoped InnerProductSpace BigOperators
namespace SpielmanGSWBalanced
open SpielmanGSWGeneral
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}

/-- Difference span is the image of zero-sum supported coefficient vectors. -/
def diffSpan (b : Fin n→E) (A : Finset (Fin n)) : Submodule ℝ E :=
  Submodule.span ℝ {w : E | ∃ i∈A,∃ j∈A,w=b i-b j}

theorem diffSpan_mono (b : Fin n→E) {A C : Finset (Fin n)} (h : A⊆C) :
    diffSpan b A≤diffSpan b C := by
  apply span_mono
  rintro w ⟨i,hi,j,hj,rfl⟩
  exact ⟨i,h hi,j,h hj,rfl⟩

theorem diff_mem (b : Fin n→E) (A : Finset (Fin n)) {i j : Fin n} (hi : i∈A) (hj : j∈A) :
    b i-b j∈diffSpan b A := subset_span ⟨i,hi,j,hj,rfl⟩

def translated (b : Fin n→E) (q : Fin n) (i : Fin n) := b i-b q

theorem translated_span_eq_diffSpan (b : Fin n→E) (A : Finset (Fin n))
    (q : Fin n) (hq : q∈A) :
    spanOf (translated b q) (A.erase q)=diffSpan b A := by
  apply le_antisymm
  · unfold spanOf
    apply span_le.mpr
    rintro w ⟨i,hi,rfl⟩
    exact diff_mem b A (mem_of_mem_erase hi) hq
  · unfold diffSpan
    apply span_le.mpr
    rintro w ⟨i,hi,j,hj,rfl⟩
    have hmem (k : Fin n) (hk : k∈A) : translated b q k ∈spanOf (translated b q) (A.erase q) := by
      by_cases h : k=q
      · subst k; simp [translated]
      · exact mem_spanOf _ (mem_erase.mpr ⟨h,hk⟩)
    have h := Submodule.sub_mem _ (hmem i hi) (hmem j hj)
    convert h using 1
    unfold translated
    abel

/-- Every zero-sum vector supported in A maps into its actual difference span. -/
theorem zeroSum_disc_mem (b : Fin n→E) (A : Finset (Fin n)) (u : Fin n→ℝ)
    (hu : ∀ i,i∉A→u i=0) (hs : ∑ i,u i=0) (q : Fin n) (hq : q∈A) :
    disc b u∈diffSpan b A := by
  have h : disc (translated b q) u∈diffSpan b A := by
    unfold disc
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i∈A
    · exact Submodule.smul_mem _ _ (diff_mem b A hi hq)
    · simp [hu i hi]
  have he : disc (translated b q) u=disc b u := by
    unfold disc translated
    simp only [smul_sub,sum_sub_distrib]
    rw [←sum_smul,hs,zero_smul,sub_zero]
  rwa [he] at h

def zeroCorrect (q : Fin n) (c : Fin n→ℝ) : Fin n→ℝ :=
  fun i=>if i=q then -∑ j,c j else c i

theorem zeroCorrect_sum (q : Fin n) (c : Fin n→ℝ) (hc : c q=0) :
    ∑ i,zeroCorrect q c i=0 := by
  have he : zeroCorrect q c = fun i=>c i+(if i=q then -(∑ j,c j) else 0) := by
    funext i
    by_cases h : i=q
    · subst i; simp [zeroCorrect,hc]
    · simp [zeroCorrect,h]
  rw [he,sum_add_distrib]
  simp

theorem zeroCorrect_disc (b : Fin n→E) (q : Fin n) (c : Fin n→ℝ) (hc : c q=0) :
    disc b (zeroCorrect q c)=disc (translated b q) c := by
  have he : zeroCorrect q c = fun i=>c i+(if i=q then -(∑ j,c j) else 0) := by
    funext i
    by_cases h : i=q
    · subst i; simp [zeroCorrect,hc]
    · simp [zeroCorrect,h]
  rw [he,disc_add]
  unfold disc translated
  simp only [smul_sub,sum_sub_distrib,ite_smul,zero_smul,sum_ite_eq',mem_univ,if_true,neg_smul]
  rw [←sum_smul]
  abel

def direction (b : Fin n→E) (A : Finset (Fin n)) (p : Fin n) (hp : p∈A)
    (q : Fin n) (hq : q∈A.erase p) : Fin n→ℝ :=
  zeroCorrect q (SpielmanGSWGeneral.direction (translated b q) (A.erase q) p
    (mem_erase.mpr ⟨(mem_erase.mp hq).1.symm,hp⟩))

theorem direction_pivot (b : Fin n→E) (A : Finset (Fin n)) (p : Fin n) (hp : p∈A)
    (q : Fin n) (hq : q∈A.erase p) :
    direction b A p hp q hq p=1 := by
  have hpq : p≠q := (mem_erase.mp hq).1.symm
  simp only [direction,zeroCorrect,if_neg hpq]
  exact (direction_valid _ _ _ _).1

theorem direction_support (b : Fin n→E) (A : Finset (Fin n)) (p : Fin n) (hp : p∈A)
    (q : Fin n) (hq : q∈A.erase p) :
    ∀ i,i∉A→direction b A p hp q hq i=0 := by
  intro i hi
  have hiq : i≠q := fun h=>hi (h ▸ mem_of_mem_erase hq)
  simp only [direction,zeroCorrect,if_neg hiq]
  exact (direction_valid _ _ _ _).2.1 i (fun h=>hi (mem_of_mem_erase h))

theorem direction_zeroSum (b : Fin n→E) (A : Finset (Fin n)) (p : Fin n) (hp : p∈A)
    (q : Fin n) (hq : q∈A.erase p) :
    ∑ i,direction b A p hp q hq i=0 := by
  unfold direction
  exact zeroCorrect_sum _ _ ((direction_valid _ _ _ _).2.1 q (by simp))

theorem direction_residual (b : Fin n→E) (A : Finset (Fin n)) (p : Fin n) (hp : p∈A)
    (q : Fin n) (hq : q∈A.erase p) :
    disc b (direction b A p hp q hq) =
      (b p-b q) - (diffSpan b (A.erase p)).starProjection (b p-b q) := by
  unfold direction
  rw [zeroCorrect_disc _ _ _ ((direction_valid _ _ _ _).2.1 q (by simp)),(direction_valid _ _ _ _).2.2]
  unfold SpielmanGSWGeneral.residual
  have he : spanOf (translated b q) ((A.erase q).erase p)=diffSpan b (A.erase p) := by
    rw [show (A.erase q).erase p=(A.erase p).erase q by ext i; simp [and_left_comm, and_assoc, and_comm],
      translated_span_eq_diffSpan b (A.erase p) q hq]
  change b p-b q - (spanOf (translated b q) ((A.erase q).erase p)).starProjection (b p-b q) =
    b p-b q - (diffSpan b (A.erase p)).starProjection (b p-b q)
  congr 1
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact he ▸ (Submodule.starProjection_apply_mem (spanOf (translated b q) ((A.erase q).erase p)) (b p-b q))
  · intro y hy
    exact Submodule.starProjection_inner_eq_zero _ _ (he.symm ▸ hy)

theorem direction_is_minimizer (b : Fin n→E) (A : Finset (Fin n)) (p : Fin n) (hp : p∈A)
    (q : Fin n) (hq : q∈A.erase p) (w : Fin n→ℝ)
    (hwp : w p=1) (hw : ∀ i,i∉A→w i=0) (hws : ∑ i,w i=0) :
    ‖disc b (direction b A p hp q hq)‖^2≤‖disc b w‖^2 := by
  let u := direction b A p hp q hq
  let W := diffSpan b (A.erase p)
  have hv : ∀ i,i∉A.erase p→w i-u i=0 := by
    intro i hi
    by_cases h : i=p
    · subst i; rw [hwp]; dsimp [u]; rw [direction_pivot]; ring
    · have ha : i∉A := fun hA=>hi (mem_erase.mpr ⟨h,hA⟩)
      rw [hw i ha]; dsimp [u]; rw [direction_support b A p hp q hq i ha,sub_zero]
  have hs : ∑ i,(w i-u i)=0 := by
    rw [sum_sub_distrib,hws,direction_zeroSum]; ring
  have hdiff := zeroSum_disc_mem b (A.erase p) _ hv hs q hq
  rw [disc_sub] at hdiff
  have hort : disc b u∈Wᗮ := by
    rw [direction_residual]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have horth : ⟪disc b u,disc b w-disc b u⟫_ℝ=0 := by
    exact (real_inner_comm _ _).trans (hort _ hdiff)
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hadd : disc b u+(disc b w-disc b u)=disc b w := by abel
  rw [hadd] at he
  nlinarith [sq_nonneg ‖disc b w-disc b u‖]

/-- Direction projection energy bound retaining the true difference norm,
    not a spurious orthogonality between whole pivot phases. -/
theorem direction_energy (b : Fin n→E) (A C : Finset (Fin n)) (hAC : A⊆C)
    (p : Fin n) (hp : p∈A) (q : Fin n) (hq : q∈A.erase p)
    (v : E) (K : ℝ) (hK : ‖b p-b q‖^2≤K) :
    ⟪disc b (direction b A p hp q hq),v⟫_ℝ^2≤
      K*(energy (diffSpan b C) v-energy (diffSpan b (A.erase p)) v) := by
  let W := diffSpan b (A.erase p)
  let V := diffSpan b C
  let u := direction b A p hp q hq
  let w := disc b u
  have hWV : W≤V := diffSpan_mono b ((erase_subset _ _).trans hAC)
  have hwV : w∈V := by
    have h := zeroSum_disc_mem b A u (direction_support b A p hp q hq)
      (direction_zeroSum b A p hp q hq) q (mem_of_mem_erase hq)
    exact diffSpan_mono b hAC h
  have hwO : w∈Wᗮ := by rw [show w=disc b (direction b A p hp q hq) from rfl,direction_residual]; exact Submodule.sub_starProjection_mem_orthogonal _
  have hn : ‖w‖≤‖b p-b q‖ := by
    rw [show w=disc b (direction b A p hp q hq) from rfl,direction_residual,← Submodule.starProjection_orthogonal_val]
    exact Submodule.norm_starProjection_apply_le _ _
  change ⟪w,v⟫_ℝ^2 ≤ K*(energy V v-energy W v)
  rw [energy_diff hWV v,inner_projection_diff hWV v w hwV hwO]
  have h := abs_real_inner_le_norm w (V.starProjection v-W.starProjection v)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hK) (sq_nonneg _))

end
end SpielmanGSWBalanced
#print axioms SpielmanGSWBalanced.direction_zeroSum
#print axioms SpielmanGSWBalanced.direction_is_minimizer
#print axioms SpielmanGSWBalanced.direction_energy
