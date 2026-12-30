import SpielmanGSWBalancedCovariance
open Finset Submodule
open scoped InnerProductSpace BigOperators
namespace SpielmanGSWBalanced
open SpielmanGSWGeneral
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}
def stepDisc (b:Fin n→E) (z:Vec n) (p:Fin n) (hp:p∈alive z) : E :=
  disc b (stepDirection b z p hp)
theorem stepDisc_geom (b:Fin n→E) (z:Vec n) (hz:bounded z) (hc:integerCount z)
    (p:Fin n) (hp:p∈alive z) (K:ℝ) (hb:∀i j,i≠j→‖b i-b j‖^2≤K) :
    stepDisc b z p hp∈diffSpan b (alive z) ∧
    stepDisc b z p hp∈(diffSpan b ((alive z).erase p))ᗮ ∧ ‖stepDisc b z p hp‖^2≤K := by
  let h:=other_alive z hz hc p hp
  let q:=((alive z).erase p).max' h
  let hq:=Finset.max'_mem _ h
  have hd : stepDisc b z p hp=disc b (direction b (alive z) p hp q hq) := by
    unfold stepDisc stepDirection
    rw [dif_pos h]
  rw [hd]
  refine ⟨zeroSum_disc_mem b _ _ (direction_support b _ p hp q hq)
    (direction_zeroSum b _ p hp q hq) q (mem_of_mem_erase hq),?_,?_⟩
  · rw [direction_residual]
    exact Submodule.sub_starProjection_mem_orthogonal _
  · rw [direction_residual,← Submodule.starProjection_orthogonal_val]
    exact (pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2).trans
      (hb _ _ (Finset.mem_erase.mp hq).1.symm)

/-- Inner-product energy bound with actual squared direction norm. -/
lemma inner_energy_le {W V:Submodule ℝ E} (hWV:W≤V) (d v:E) (hdV:d∈V) (hdW:d∈Wᗮ) :
    ⟪d,v⟫_ℝ^2≤‖d‖^2*(energy V v-energy W v) := by
  rw [energy_diff hWV v,inner_projection_diff hWV v d hdV hdW]
  have h:=pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm d (V.starProjection v-W.starProjection v)) 2
  rwa [sq_abs,mul_pow] at h

/-- The increment of the direction lies in the lost nonpivot difference space,
even if the reference vertex used by the implementation changes. -/
theorem innovation (b:Fin n→E) (z z':Vec n) (hz:bounded z) (hz':bounded z')
    (hc:integerCount z) (hc':integerCount z') (p:Fin n) (hp:p∈alive z) (hp':p∈alive z')
    (hsub:alive z'⊆alive z) (K:ℝ) (hb:∀i j,i≠j→‖b i-b j‖^2≤K) (v:E) :
    let d:=stepDisc b z p hp
    let d':=stepDisc b z' p hp'
    let W:=diffSpan b ((alive z).erase p)
    let W':=diffSpan b ((alive z').erase p)
    ‖d'‖^2=‖d‖^2+‖d'-d‖^2 ∧
    (⟪d',v⟫_ℝ-⟪d,v⟫_ℝ)^2≤‖d'-d‖^2*(energy W v-energy W' v) := by
  dsimp only
  let d:=stepDisc b z p hp
  let d':=stepDisc b z' p hp'
  let W:=diffSpan b ((alive z).erase p)
  let W':=diffSpan b ((alive z').erase p)
  have hW:W'≤W:=diffSpan_mono b (erase_subset_erase _ hsub)
  obtain ⟨hdV,hdW,hdK⟩:=stepDisc_geom b z hz hc p hp K hb
  obtain ⟨hdV',hdW',hdK'⟩:=stepDisc_geom b z' hz' hc' p hp' K hb
  have hdiff : d'-d∈W := by
    let u:=stepDirection b z p hp
    let u':=stepDirection b z' p hp'
    let h:=other_alive z hz hc p hp
    let q:=((alive z).erase p).max' h
    let hq:=max'_mem _ h
    have hs : ∀i,i∉(alive z).erase p→(u'-u) i=0 := by
      intro i hi
      change u' i-u i=0
      by_cases he:i=p
      · subst i; rw [show u' p=1 from step_pivot _ _ _ _,show u p=1 from step_pivot _ _ _ _]; ring
      · have hi':i∉alive z:=fun h=>hi (mem_erase.mpr ⟨he,h⟩)
        rw [show u' i=0 from step_support b z' p hp' i (fun h=>hi' (hsub h)),
            show u i=0 from step_support b z p hp i hi']; ring
    have hzsum : ∑i,(u'-u) i=0 := by
      simp only [Pi.sub_apply,sum_sub_distrib]
      rw [show ∑i,u' i=0 from step_zeroSum _ _ _ _ (other_alive z' hz' hc' p hp'),
          show ∑i,u i=0 from step_zeroSum _ _ _ _ h,sub_zero]
    have hh:=zeroSum_disc_mem b _ _ hs hzsum q hq
    change disc b (fun i=>u' i-u i)∈W at hh
    rw [disc_sub] at hh
    exact hh
  have hO : d'-d∈W'ᗮ := Submodule.sub_mem _ hdW' (fun y hy=>hdW y (hW hy))
  have hout : ⟪d,d'-d⟫_ℝ=0 := (real_inner_comm _ _).trans (hdW _ hdiff)
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hout
  rw [show d+(d'-d)=d' by abel] at hh
  refine ⟨by simpa only [pow_two] using hh,?_⟩
  rw [←inner_sub_left]
  exact inner_energy_le hW _ _ hdiff hO
#print axioms stepDisc_geom
#print axioms innovation
end
end SpielmanGSWBalanced
