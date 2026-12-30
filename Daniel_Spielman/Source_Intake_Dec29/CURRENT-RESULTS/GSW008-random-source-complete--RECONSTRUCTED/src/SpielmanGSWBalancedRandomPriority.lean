import SpielmanGSWBalancedTailComplete
namespace SpielmanGSWBalanced
open Finset SpielmanGSWGeneral
noncomputable section
variable {n d : ℕ}

def priorityExpect (X : Fin n → Fin d → ℝ) (φ ξ : ℝ) (z : Vec n)
    (f : Vec n → ℝ) (p : Equiv.Perm (Fin n)) : ℝ :=
  expect (augmented (fun i => X (p i)) φ ξ)
    (fun w => f (fun i => w (p.symm i))) n (fun i => z (p i)) none

def mixedExpect (X : Fin n → Fin d → ℝ) (φ ξ : ℝ) (z : Vec n)
    (q : Equiv.Perm (Fin n) → ℝ) (f : Vec n → ℝ) : ℝ :=
  ∑ p, q p * priorityExpect X φ ξ z f p

theorem perm_integerCount (z : Vec n) (hc : integerCount z) (p : Equiv.Perm (Fin n)) :
    integerCount (fun i => z (p i)) := by
  obtain ⟨k,hk⟩ := hc
  refine ⟨k,?_⟩
  rw [Equiv.sum_comp p (fun i => (z i+1)/2)]
  exact hk

theorem priority_mgf_bound (X : Fin n→Fin d→ℝ) (φ ξ : ℝ)
    (hφ : 0<φ) (hφ1 : φ<1) (hξ : 0<ξ)
    (hX : ∀ i,∑ j,(X i j)^2≤ξ^2)
    (z : Vec n) (hz : bounded z) (hc : integerCount z)
    (μ : Vec n) (a : ℝ) (β : Fin d→ℝ) (p : Equiv.Perm (Fin n)) :
    priorityExpect X φ ξ z (fun w => Real.exp (∑ i, μ i*(w i-z i))) p ≤
      Real.exp ((4-2*φ)*((∑ i,(μ i-a-∑ k,X i k*β k)^2)/φ+ξ^2/(1-φ)*(∑ k,(β k)^2))/2) := by
  have h := all_fixed_size_ridge_subgaussian (fun i => X (p i)) φ ξ hφ hφ1 hξ
    (fun i => hX (p i)) (fun i => z (p i)) (fun i => hz (p i))
    (perm_integerCount z hc p) (fun i => μ (p i)) a β
  rw [Equiv.sum_comp p (fun i => (μ i-a-∑ k,X i k*β k)^2)] at h
  unfold priorityExpect
  have he (w : Vec n) : (∑ i, μ i*(w (p.symm i)-z i)) =
      ∑ i, μ (p i)*(w i-z (p i)) := by
    rw [← Equiv.sum_comp p (fun i => μ i*(w (p.symm i)-z i))]
    simp
  simp_rw [he]
  exact h

theorem mixed_mgf_bound (X : Fin n→Fin d→ℝ) (φ ξ : ℝ)
    (hφ : 0<φ) (hφ1 : φ<1) (hξ : 0<ξ)
    (hX : ∀ i,∑ j,(X i j)^2≤ξ^2)
    (z : Vec n) (hz : bounded z) (hc : integerCount z)
    (μ : Vec n) (a : ℝ) (β : Fin d→ℝ)
    (q : Equiv.Perm (Fin n) → ℝ) (hq : ∀ p, 0≤q p) (hsum : ∑ p,q p=1) :
    mixedExpect X φ ξ z q (fun w => Real.exp (∑ i, μ i*(w i-z i))) ≤
      Real.exp ((4-2*φ)*((∑ i,(μ i-a-∑ k,X i k*β k)^2)/φ+ξ^2/(1-φ)*(∑ k,(β k)^2))/2) := by
  unfold mixedExpect
  calc
    _ ≤ ∑ p,q p * Real.exp ((4-2*φ)*((∑ i,(μ i-a-∑ k,X i k*β k)^2)/φ+ξ^2/(1-φ)*(∑ k,(β k)^2))/2) :=
      sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left
        (priority_mgf_bound X φ ξ hφ hφ1 hξ hX z hz hc μ a β p) (hq p))
    _ = _ := by rw [←sum_mul,hsum,one_mul]

theorem mixed_normalized (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (z : Vec n)
    (q : Equiv.Perm (Fin n) → ℝ) (hsum : ∑ p,q p=1) :
    mixedExpect X φ ξ z q (fun _ => 1) = 1 := by
  unfold mixedExpect priorityExpect
  simp_rw [expect_normalized,mul_one]
  exact hsum

theorem mixed_nonnegative (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (z : Vec n)
    (q : Equiv.Perm (Fin n) → ℝ) (hq : ∀ p, 0≤q p)
    (f : Vec n → ℝ) (hf : ∀ w, 0≤f w) :
    0 ≤ mixedExpect X φ ξ z q f := by
  unfold mixedExpect priorityExpect
  exact sum_nonneg (fun p _ => mul_nonneg (hq p) (expect_nonneg _ _ (fun w => hf _) _ _ _))

theorem mixed_coordinate_mean (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (z : Vec n)
    (q : Equiv.Perm (Fin n) → ℝ) (hsum : ∑ p,q p=1) (i : Fin n) :
    mixedExpect X φ ξ z q (fun w => w i) = z i := by
  unfold mixedExpect priorityExpect
  simp_rw [coordinate_mean,Equiv.apply_symm_apply]
  rw [←sum_mul,hsum,one_mul]

def uniformPriority (n : ℕ) (p : Equiv.Perm (Fin n)) : ℝ :=
  1 / Fintype.card (Equiv.Perm (Fin n))

theorem uniformPriority_nonneg (n : ℕ) (p : Equiv.Perm (Fin n)) : 0 ≤ uniformPriority n p :=
  div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem uniformPriority_sum (n : ℕ) : ∑ p : Equiv.Perm (Fin n),uniformPriority n p = 1 := by
  have hn : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniformPriority,hn]

theorem actual_uniform_mgf (X : Fin n→Fin d→ℝ) (φ ξ : ℝ)
    (hφ : 0<φ) (hφ1 : φ<1) (hξ : 0<ξ)
    (hX : ∀ i,∑ j,(X i j)^2≤ξ^2)
    (z : Vec n) (hz : bounded z) (hc : integerCount z)
    (μ : Vec n) (a : ℝ) (β : Fin d→ℝ) :
    mixedExpect X φ ξ z (uniformPriority n) (fun w => Real.exp (∑ i, μ i*(w i-z i))) ≤
      Real.exp ((4-2*φ)*((∑ i,(μ i-a-∑ k,X i k*β k)^2)/φ+ξ^2/(1-φ)*(∑ k,(β k)^2))/2) :=
  mixed_mgf_bound X φ ξ hφ hφ1 hξ hX z hz hc μ a β _ (uniformPriority_nonneg n) (uniformPriority_sum n)

theorem mixed_fixed_size (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (z : Vec n)
    (hz : bounded z) (k : ℕ) (hk : countReal z=(k:ℝ))
    (q : Equiv.Perm (Fin n) → ℝ) (hsum : ∑ p,q p=1) :
    mixedExpect X φ ξ z q
      (fun w=>if (∀ i,|w i|=1) ∧ treatedCount w=k then 1 else 0)=1 := by
  unfold mixedExpect
  have hP (p : Equiv.Perm (Fin n)) :
      priorityExpect X φ ξ z
        (fun w=>if (∀ i,|w i|=1) ∧ treatedCount w=k then 1 else 0) p=1 := by
    unfold priorityExpect
    have hzP : bounded (fun i=>z (p i)) := fun i=>hz (p i)
    have hkP : countReal (fun i=>z (p i))=(k:ℝ) := by
      unfold countReal at *
      rw [Equiv.sum_comp p (fun i => (z i+1)/2)]
      exact hk
    have hcP : integerCount (fun i=>z (p i)) := ⟨(k:ℤ),by simpa [countReal] using hkP⟩
    apply expect_terminal_and_fixed _ _ _ _ _ _ hzP hcP
    · simpa using card_le_univ (alive (fun i=>z (p i)))
    · intro w hw hcount
      have hsign : ∀i, |w (p.symm i)|=1 := fun i => hw (p.symm i)
      have hcW : countReal (fun i=>w (p.symm i))=(k:ℝ) := by
        unfold countReal
        rw [Equiv.sum_comp p.symm (fun i => (w i+1)/2)]
        exact hcount.trans hkP
      have ht : treatedCount (fun i=>w (p.symm i))=k := by
        exact_mod_cast ((treatedCount_eq_countReal _ hsign).trans hcW)
      simp [hsign,ht]
  simp_rw [hP,mul_one]
  exact hsum

#print axioms mixed_fixed_size
#print axioms actual_uniform_mgf
#print axioms mixed_mgf_bound
#print axioms mixed_normalized
#print axioms mixed_nonnegative
#print axioms mixed_coordinate_mean
end
end SpielmanGSWBalanced
