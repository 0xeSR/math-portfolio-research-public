module

public import Solution

@[expose] public section

/- Independently exported dependencies at the exact author repository commit
c9a7b6da42ab9ed711530831add1cac2e5467627, Lean 4.35.0.
The conditional-atom estimate of Vu 11.6 is separate; this file exposes
the Xie cube-section, rank, and structured-null inputs as actual theorems. -/
namespace VuXie435
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open BooleanThreshold Classical
noncomputable section

theorem clean_span_input :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (Nat.card {v : Fin n → Fin (n + 1) → Bool // ¬ SignSpanGood v} : ℝ) ≤
        (C / (n : ℝ) ^ 99) * ((2 : ℝ) ^ (n + 1)) ^ n := by
  obtain ⟨η,hη,s₀,hlarge⟩ := kks_large_support_atom_bound
  have hb : 0 < η/2 := by positivity
  have comparison := eventually_binaryModularDetZeroComparison_succ
    (((3+105)*102+105)*102) ((3+105)*102)
  have hmoment := smallPrimeLogMoment_of_polynomial_det_zero_comparisons (by norm_num : 1 ≤ 105) comparison
  have hprimes := polynomial_prime_bound_direct (K := 105) le_rfl
  have hcokernel := cokernel_bound_of_log_moment_and_large_primes hb hmoment hprimes
  exact sign_span_bound_of_cokernel_and_small_relations hb hcokernel
    (small_relation_fraction_poly_of_large_support hη s₀ hlarge)

theorem rect_input (n r : ℕ) (hr : 1≤r) (hrn : r<n) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
      |(signLaw n r).real {v | ¬ LinearIndependent ℝ v} - 2 * (r.choose 2 : ℝ) / 2 ^ n| ≤
        C * Real.exp (-c * (n : ℝ)) / 2 ^ n := by
  obtain ⟨c,hc,C,hC,h⟩ := BooleanThreshold.theorem7
  exact ⟨c,hc,C,hC,h n r hr hrn⟩

theorem rect_uniform_input :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ n r : ℕ, 1≤r → r<n →
      |(signLaw n r).real {v | ¬ LinearIndependent ℝ v} - 2 * (r.choose 2 : ℝ) / 2 ^ n| ≤
        C * Real.exp (-c * (n : ℝ)) / 2 ^ n :=
  BooleanThreshold.theorem7

theorem structured_input :
    ∃ δ > (0 : ℝ), δ < 1 ∧ ∃ ρ > (0 : ℝ), ρ < 1 ∧
      ∃ a ≥ (1 / 4 : ℝ), a < 1 / 2 ∧ ∃ D > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        (uniformOn Set.univ).real (structuredNullEvent n (almostConstantUnitVectors n δ ρ)) ≤
          2 * (n.choose 2 : ℝ) / 2 ^ n + D * a ^ n :=
  almostConstant_null_probability

def rectBool (n r : ℕ) : Set (Fin r → Fin n → Bool) :=
  {v | ¬ LinearIndependent ℝ (fun i => realSigns (v i)) ∧
    ¬ pairCollision (fun i => realSigns (v i))}

/-- Exact expression of rank deficit after removing signed duplicate rows. -/
theorem rect_bool_difference (n r : ℕ) :
    (uniformOn Set.univ).real (rectBool n r) =
      (signLaw n r).real {v | ¬ LinearIndependent ℝ v} -
      (signLaw n r).real {v | pairCollision v} := by
  let D : Set (Fin r → Fin n → Bool) := {v | ¬ LinearIndependent ℝ (fun i => realSigns (v i))}
  let F : Set (Fin r → Fin n → Bool) := {v | pairCollision (fun i => realSigns (v i))}
  have hsub : F⊆D := fun _ h => pairCollision_not_linearIndependent h
  have he : rectBool n r = D\F := by ext v; rfl
  rw [he, signLaw_real_apply, signLaw_real_apply]
  change _ = (uniformOn Set.univ).real D - (uniformOn Set.univ).real F
  have hF : MeasurableSet F := (Set.toFinite F).measurableSet
  rw [measureReal_sdiff hsub hF]

theorem rect_bool_input :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ n r : ℕ, 1≤r → r<n →
      (uniformOn Set.univ).real (rectBool n r) ≤
        C * Real.exp (-c * (n : ℝ)) / 2 ^ n + 2*(n:ℝ)^4/4^n := by
  obtain ⟨c,hc,C,hC,h⟩ := rect_uniform_input
  refine ⟨c,hc,C,hC,?_⟩
  intro n r hr hrn
  have h1 := (abs_le.mp (h n r hr hrn)).2
  have h2 := (abs_le.mp (pairCollision_probability_error n r hrn)).1
  rw [rect_bool_difference]
  linarith

/-- Public rederivation of the source's private two-coordinate witness lemma.
The argument follows NonPairSquare.lean at the pinned Apache-2.0-licensed commit. -/
theorem pair_witness {n r : ℕ} {v : Fin r → Fin n → ℝ}
    (h : pairCollision v) : ∃ a : Fin r → ℝ,
      (Finset.univ.filter fun k => a k ≠ 0).card = 2 ∧ ∑ k, a k • v k = 0 := by
  classical
  obtain ⟨i,j,hij,hp⟩ := h
  obtain ⟨t,ht,he⟩ : ∃ t : ℝ, t≠0 ∧ v i=t • v j := by
    rcases hp with h | h
    · exact ⟨1, by simp, by simpa using h⟩
    · exact ⟨-1, by simp, by simpa using h⟩
  let a := fun k : Fin r => if k=i then (1:ℝ) else if k=j then -t else 0
  have hsup : (Finset.univ.filter fun k => a k ≠ 0) = {i,j} := by
    ext k
    by_cases hk : k=i
    · simp [a,hk]
    · simp [a,hk,ht]
  refine ⟨a, by simp [hsup,hij.ne], ?_⟩
  have hsum : (∑ k ∈ ({i,j}:Finset (Fin r)), a k • v k) = ∑ k,a k • v k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hz : a k=0 := by
      by_contra hne
      exact hk (hsup ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩)
    rw [hz,zero_smul]
  rw [← hsum,Finset.sum_pair hij.ne,he]
  simp [a,hij.ne',neg_smul]

theorem pair_subset_structured (n : ℕ) (δ ρ : ℝ) (hδ : 2≤δ*n) (hρ : 0≤ρ) :
    squarePairEvent n ⊆ structuredNullEvent n (almostConstantUnitVectors n δ ρ) := by
  intro v hv
  obtain ⟨a,ha2,horth⟩ := pair_witness hv
  obtain ⟨t,_,ht⟩ := supportTwo_scaled_almostConstant hδ hρ a ha2
  refine ⟨t • a,ht,?_⟩
  have he := sum_smul_eq_zero_iff.mp horth
  intro j
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,he j,mul_zero]

theorem structured_residual_input :
    ∃ δ > (0 : ℝ), δ < 1 ∧ ∃ ρ > (0 : ℝ), ρ < 1 ∧
      ∃ a ≥ (1 / 4 : ℝ), a < 1 / 2 ∧ ∃ D > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        (uniformOn Set.univ).real
          (structuredNullEvent n (almostConstantUnitVectors n δ ρ) \ squarePairEvent n) ≤
          D*a^n+2*(n:ℝ)^4/4^n := by
  obtain ⟨δ,hδ,hδ1,ρ,hρ,hρ1,a,ha,ha1,D,hD,h⟩ := structured_input
  obtain ⟨N,hN⟩ := exists_nat_ge (2/δ)
  refine ⟨δ,hδ,hδ1,ρ,hρ,hρ1,a,ha,ha1,D,hD,?_⟩
  filter_upwards [h,eventually_ge_atTop N] with n hn hnN
  have hlarge : 2≤δ*(n:ℝ) := by
    have hcast : (N:ℝ)≤n := by exact_mod_cast hnN
    have ht : 2/δ≤(n:ℝ) := hN.trans hcast
    simpa [mul_comm] using (div_le_iff₀ hδ).mp ht
  have hsub := pair_subset_structured n δ ρ hlarge hρ.le
  have hmeas : MeasurableSet (squarePairEvent n) := (Set.toFinite _).measurableSet
  rw [measureReal_sdiff hsub hmeas,squarePair_probability]
  have hp := (abs_le.mp (pairCollision_probability_error_le n n le_rfl)).1
  linarith


theorem rect_card_input :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ n r : ℕ, 1≤r → r<n →
      (Nat.card {v : Fin r → Fin n → Bool // v∈rectBool n r}:ℝ) /
        ((2:ℝ)^n)^r ≤ C*Real.exp (-c*(n:ℝ))/2^n+2*(n:ℝ)^4/4^n := by
  obtain ⟨c,hc,C,hC,h⟩ := rect_bool_input
  refine ⟨c,hc,C,hC,?_⟩
  intro n r hr hrn
  have h' := h n r hr hrn
  rw [uniformOn_univ_real_eq_card] at h'
  simpa only [Nat.card_coe_set_eq,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using h'

theorem structured_residual_card_input :
    ∃ δ > (0 : ℝ), δ < 1 ∧ ∃ ρ > (0 : ℝ), ρ < 1 ∧
      ∃ a ≥ (1 / 4 : ℝ), a < 1 / 2 ∧ ∃ D > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (Nat.card {v : Fin n → Fin n → Bool //
        v∈structuredNullEvent n (almostConstantUnitVectors n δ ρ) \ squarePairEvent n}:ℝ) /
        ((2:ℝ)^n)^n ≤ D*a^n+2*(n:ℝ)^4/4^n := by
  obtain ⟨δ,hδ,hδ1,ρ,hρ,hρ1,a,ha,ha1,D,hD,h⟩ := structured_residual_input
  refine ⟨δ,hδ,hδ1,ρ,hρ,hρ1,a,ha,ha1,D,hD,?_⟩
  filter_upwards [h] with n hn
  rw [uniformOn_univ_real_eq_card] at hn
  simpa only [Nat.card_coe_set_eq,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using hn

#print axioms rect_card_input
#print axioms structured_residual_card_input

#print axioms pair_witness
#print axioms pair_subset_structured
#print axioms structured_residual_input

#print axioms clean_span_input
#print axioms rect_uniform_input
#print axioms structured_input
#print axioms rect_bool_input
end
end VuXie435

/- The next namespace uses the exact definitions copied in the 4.19
StubbornXieModel / StubbornVu116Assembly interface; the following exports
are definitionally equal to the author source theorems in Lean 4.35 itself.
This documents the precise multi-toolchain bridge, even before any local
full-library version migration succeeds. -/
namespace Vu435Mirror
open Filter MeasureTheory ProbabilityTheory Finset Classical
open scoped BigOperators ENNReal NNReal
noncomputable section

def realSigns {n : ℕ} (x : Fin n → Bool) : Fin n → ℝ :=
  fun j => if x j then 1 else -1

def SignSpanGood {ι : Type*} {n : ℕ} (v : ι → Fin n → Bool) : Prop :=
  LinearIndependent ℝ (realSigns ∘ v) ∧
    ∀ x : Fin n → Bool, realSigns x ∈ Submodule.span ℝ (Set.range (realSigns ∘ v)) →
      ∃ i, realSigns x = realSigns (v i) ∨ realSigns x = -realSigns (v i)

def pairCollision {n r : ℕ} (v : Fin r → Fin n → ℝ) : Prop :=
  ∃ i j, i < j ∧ (v i = v j ∨ v i = -v j)

def rectBool (n r : ℕ) : Set (Fin r → Fin n → Bool) :=
  {v | ¬ LinearIndependent ℝ (fun i => realSigns (v i)) ∧
    ¬ pairCollision (fun i => realSigns (v i))}

def almostConstantUnitVectors (N : ℕ) (η ρ : ℝ) : Set (Fin N→ℝ) :=
  {x | (∑ i,(x i)^2)=1 ∧ ∃ a : ℝ, (1-η)*(N:ℝ)≤
    ((univ.filter (fun i => |x i-a|≤ρ/Real.sqrt N)).card:ℝ)}

def structuredNullEvent (N : ℕ) (V : Set (Fin N→ℝ)) : Set (Fin N→Fin N→Bool) :=
  {M | ∃ x∈V, ∀ r, ∑ k,x k*realSigns (M r) k=0}

def squarePairEvent (N : ℕ) : Set (Fin N→Fin N→Bool) :=
  {M | pairCollision (fun i j => realSigns (M j) i)}

theorem mirror_sign_eq {n : ℕ} : @realSigns n = @BooleanThreshold.realSigns n := rfl
theorem mirror_span_eq {ι : Type*} {n : ℕ} :
    @SignSpanGood ι n = @BooleanThreshold.SignSpanGood ι n := rfl
theorem mirror_rect_eq (n r : ℕ) : rectBool n r = VuXie435.rectBool n r := rfl
theorem mirror_structured_eq (N : ℕ) (η ρ : ℝ) :
    structuredNullEvent N (almostConstantUnitVectors N η ρ) =
      BooleanThreshold.structuredNullEvent N (BooleanThreshold.almostConstantUnitVectors N η ρ) := rfl
theorem mirror_pair_eq (N : ℕ) : squarePairEvent N = BooleanThreshold.squarePairEvent N := rfl

theorem mirrored_clean_span_input :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (Nat.card {v : Fin n → Fin (n + 1) → Bool // ¬ SignSpanGood v} : ℝ) ≤
        (C / (n : ℝ) ^ 99) * ((2 : ℝ) ^ (n + 1)) ^ n :=
  VuXie435.clean_span_input

theorem mirrored_rect_card_input :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ n r : ℕ, 1≤r → r<n →
      (Nat.card {v : Fin r → Fin n → Bool // v∈rectBool n r}:ℝ) /
        ((2:ℝ)^n)^r ≤ C*Real.exp (-c*(n:ℝ))/2^n+2*(n:ℝ)^4/4^n :=
  VuXie435.rect_card_input

theorem mirrored_structured_residual_card_input :
    ∃ δ > (0 : ℝ), δ < 1 ∧ ∃ ρ > (0 : ℝ), ρ < 1 ∧
      ∃ a ≥ (1 / 4 : ℝ), a < 1 / 2 ∧ ∃ D > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (Nat.card {v : Fin n → Fin n → Bool //
        v∈structuredNullEvent n (almostConstantUnitVectors n δ ρ) \ squarePairEvent n}:ℝ) /
        ((2:ℝ)^n)^n ≤ D*a^n+2*(n:ℝ)^4/4^n :=
  VuXie435.structured_residual_card_input

#print axioms mirrored_clean_span_input
#print axioms mirrored_rect_card_input
#print axioms mirrored_structured_residual_card_input
end
end Vu435Mirror
