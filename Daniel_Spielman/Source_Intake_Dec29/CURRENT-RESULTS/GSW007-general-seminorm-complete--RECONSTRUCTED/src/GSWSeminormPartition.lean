import GSWSeminormHT
namespace GSWSeminorm
noncomputable section
open Finset Set
variable {ι : Type} [Fintype ι]

def differenceMap (a : ι → ℝ) (k : ι) : Outcome ι →ₗ[ℝ] Outcome ι where
  toFun x := (fun i => a k*x.1 i-a i*x.1 k, x.2)
  map_add' x y := by
    apply Prod.ext
    · funext i
      change a k*(x.1 i+y.1 i)-a i*(x.1 k+y.1 k) =
        (a k*x.1 i-a i*x.1 k)+(a k*y.1 i-a i*y.1 k)
      ring
    · rfl
  map_smul' c x := by
    apply Prod.ext
    · funext i
      change a k*(c*x.1 i)-a i*(c*x.1 k) = c*(a k*x.1 i-a i*x.1 k)
      ring
    · rfl

def partitionSeminorm (a : ι → ℝ) (k : ι) : Seminorm ℝ (Outcome ι) :=
  (normSeminorm ℝ (Outcome ι)).comp (differenceMap a k)

theorem partition_zero_iff (a : ι → ℝ) (k : ι) (hk : a k ≠ 0) (x : Outcome ι) :
    partitionSeminorm a k x = 0 ↔ ∃ c : ℝ, x = c • ((a,0) : Outcome ι) := by
  change ‖differenceMap a k x‖ = 0 ↔ _
  rw [norm_eq_zero]
  constructor
  · intro h
    refine ⟨x.1 k / a k,?_⟩
    apply Prod.ext
    · funext i
      have he := congrFun (congrArg Prod.fst h) i
      change a k*x.1 i-a i*x.1 k = 0 at he
      change x.1 i = (x.1 k / a k)*a i
      field_simp
      nlinarith
    · simpa using congrArg Prod.snd h
  · rintro ⟨c,rfl⟩
    apply Prod.ext
    · funext i
      change a k*(c*a i)-a i*(c*a k) = 0
      ring
    · simp [differenceMap]

def halfProp : ι → ℝ := fun _ => 1/2
def signedSum (a : ι → ℝ) (s : Assign ι) : ℝ :=
  ∑ i, ((2*indicator s i-1)*a i)

theorem htError_half_single (a : ι → ℝ) (s : Assign ι) :
    htError halfProp s (a,0) = signedSum a s / Fintype.card ι := by
  change (∑ i, ((indicator s i / (1/2:ℝ) - 1)*a i +
      (1-(1-indicator s i)/(1-1/2))*0)) / _ = _
  unfold signedSum
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem partition_atom_iff [Nonempty ι] (a : ι → ℝ) (k : ι) (hk : a k ≠ 0) (s : Assign ι) :
    annihilating (partitionSeminorm a k) halfProp s ↔ signedSum a s = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro h
    have hz := (partition_zero_iff a k hk (a,0)).mpr ⟨1,by simp⟩
    have hh := h (a,0) hz
    rw [htError_half_single] at hh
    exact (div_eq_zero_iff.mp hh).resolve_right hn
  · intro h x hx
    obtain ⟨c,rfl⟩ := (partition_zero_iff a k hk x).mp hx
    rw [map_smul,htError_half_single,h,zero_div,smul_zero]

def opposite (s : Assign ι) : Assign ι := fun i => !s i
theorem indicator_opp (s : Assign ι) (i : ι) :
    indicator (opposite s) i = 1-indicator s i := by
  cases h : s i <;> simp [indicator,opposite,h]
theorem signedSum_opp (a : ι → ℝ) (s : Assign ι) :
    signedSum a (opposite s) = -signedSum a s := by
  unfold signedSum
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [indicator_opp]
  ring

theorem uniform_partition_feasibility [Nonempty ι] (a : ι → ℝ) (k : ι) (hk : a k ≠ 0) :
    halfProp ∈ convexHull ℝ (admissibleIndicators (partitionSeminorm a k) halfProp) ↔
    ∃ s : Assign ι, signedSum a s = 0 := by
  constructor
  · intro h
    obtain ⟨Ω,_,w,v,hw,hs,hv,hm⟩ := mem_convexHull_iff_exists_fintype.mp h
    have hn : Nonempty Ω := by
      by_contra hne
      haveI : IsEmpty Ω := not_nonempty_iff.mp hne
      simp at hs
    obtain ⟨j⟩ := hn
    obtain ⟨s,ha,_⟩ := hv j
    exact ⟨s,(partition_atom_iff a k hk s).mp ha⟩
  · rintro ⟨s,hs⟩
    let f : Bool → Assign ι := fun b => if b then s else opposite s
    refine mem_convexHull_of_exists_fintype (fun _ : Bool => (1/2:ℝ)) (fun b => indicator (f b))
      (fun _ => by norm_num) ?_ ?_ ?_
    · norm_num [Fintype.sum_bool] <;> rfl
    · intro b
      refine ⟨f b,(partition_atom_iff a k hk (f b)).mpr ?_,rfl⟩
      cases b <;> simp [f,hs,signedSum_opp]
    · funext i
      simp [Fintype.sum_bool,f,Finset.sum_apply,indicator_opp,halfProp]
      ring

theorem actual_partition_reduction [Nonempty ι] (a : ι → ℝ) (k : ι) (hk : a k ≠ 0) :
    (∃ (Ω : Type) (_ : Fintype Ω) (s : Ω → Assign ι) (w : Ω → ℝ),
        law w ∧ marginals halfProp s w ∧
        (∃ C : ℝ, ∀ x, partitionSeminorm a k x ≤ 1 →
            (∑ j, w j*(htEstimate halfProp (s j) x-ate x)^2) ≤ C)) ↔
    ∃ s : Assign ι, signedSum a s = 0 := by
  rw [actual_feasibility_iff,uniform_partition_feasibility a k hk]

#print axioms partition_zero_iff
#print axioms uniform_partition_feasibility
#print axioms actual_partition_reduction
end
end GSWSeminorm
