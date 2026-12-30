import SpielmanGSWBalancedHTSource
namespace SpielmanGSWBalanced
open Finset SpielmanGSWGeneral
noncomputable section
variable {n d : ℕ}

theorem balanced_expect_mono {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (b : Fin n → E)
    (f g : Vec n → ℝ) (h : ∀ w, f w ≤ g w) (fuel : ℕ) (z : Vec n) (old : Option (Fin n)) :
    expect b f fuel z old ≤ expect b g fuel z old := by
  induction fuel generalizing z old with
  | zero => exact h z
  | succ k ih =>
    by_cases ha : (alive z).Nonempty
    · rw [expect_unfold b f k z old ha,expect_unfold b g k z old ha]
      have hp := stepProb_bounds b z (picked (alive z) ha old) (picked_mem _ _ _)
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _) hp.1)
        (mul_le_mul_of_nonneg_left (ih _ _) (sub_nonneg.mpr hp.2))
    · simpa [expect,ha] using h z

theorem mixed_mono (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (z : Vec n)
    (q : Equiv.Perm (Fin n) → ℝ) (hq : ∀ p,0≤q p)
    (f g : Vec n → ℝ) (h : ∀ w,f w≤g w) :
    mixedExpect X φ ξ z q f ≤ mixedExpect X φ ξ z q g := by
  unfold mixedExpect priorityExpect
  exact sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left
    (balanced_expect_mono _ _ _ (fun w => h _) _ _ _) (hq p))

theorem balanced_expect_const_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (b : Fin n → E)
    (f : Vec n → ℝ) (c : ℝ) (fuel : ℕ) (z : Vec n) (old : Option (Fin n)) :
    expect b (fun w=>c*f w) fuel z old=c*expect b f fuel z old := by
  induction fuel generalizing z old with
  | zero => rfl
  | succ k ih =>
    by_cases ha : (alive z).Nonempty
    · rw [expect_unfold b _ k z old ha,expect_unfold b f k z old ha,ih,ih]
      ring
    · simp [expect,ha]

theorem balanced_expect_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (b : Fin n → E)
    (f g : Vec n → ℝ) (fuel : ℕ) (z : Vec n) (old : Option (Fin n)) :
    expect b (fun w=>f w+g w) fuel z old=
      expect b f fuel z old+expect b g fuel z old := by
  induction fuel generalizing z old with
  | zero => rfl
  | succ k ih =>
    by_cases ha : (alive z).Nonempty
    · rw [expect_unfold b _ k z old ha,expect_unfold b f k z old ha,expect_unfold b g k z old ha,ih,ih]
      ring
    · simp [expect,ha]

theorem mixed_const_mul (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (z : Vec n)
    (q : Equiv.Perm (Fin n) → ℝ) (c : ℝ) (f : Vec n → ℝ) :
    mixedExpect X φ ξ z q (fun w=>c*f w)=c*mixedExpect X φ ξ z q f := by
  unfold mixedExpect priorityExpect
  simp_rw [balanced_expect_const_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  ring

theorem mixed_add (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (z : Vec n)
    (q : Equiv.Perm (Fin n) → ℝ) (f g : Vec n → ℝ) :
    mixedExpect X φ ξ z q (fun w=>f w+g w)=
      mixedExpect X φ ξ z q f+mixedExpect X φ ξ z q g := by
  unfold mixedExpect priorityExpect
  simp_rw [balanced_expect_add,mul_add,sum_add_distrib]

def sourceProxy (X : Fin n→Fin d→ℝ) (φ ξ : ℝ) (π y₁ y₀ : Vec n)
    (a : ℝ) (β : Fin d→ℝ) : ℝ :=
  (4-2*φ)*((∑ i,(sourceμ π y₁ y₀ i-a-∑ k,X i k*β k)^2)/φ+
      ξ^2/(1-φ)*(∑ k,(β k)^2))

theorem sourceHT_scaled_mgf (hn : 0 < n) (X : Fin n→Fin d→ℝ) (φ ξ : ℝ)
    (hφ : 0<φ) (hφ1 : φ<1) (hξ : 0<ξ)
    (hX : ∀ i,∑ j,(X i j)^2≤ξ^2)
    (π y₁ y₀ : Vec n) (hπ : ∀ i,0<π i ∧ π i<1) (k : ℤ) (hk : ∑ i,π i=(k:ℝ))
    (q : Equiv.Perm (Fin n) → ℝ) (hq : ∀ p,0≤q p) (hsum : ∑ p,q p=1)
    (t a : ℝ) (β : Fin d→ℝ) :
    mixedExpect X φ ξ (initProp π) q
      (fun w => Real.exp (t*(n:ℝ)*(sourceHT π y₁ y₀ w-sourceATE y₁ y₀))) ≤
      Real.exp (t^2*sourceProxy X φ ξ π y₁ y₀ a β/2) := by
  apply (sourceHT_mgf hn X φ ξ hφ hφ1 hξ hX π y₁ y₀ hπ k hk q hq hsum t a β).trans_eq
  congr 1
  have hx (i : Fin n) :
      t*sourceμ π y₁ y₀ i-t*a-∑ j,X i j*(t*β j) =
      t*(sourceμ π y₁ y₀ i-a-∑ j,X i j*β j) := by
    have hh : (∑ j, X i j*(t*β j)) = t*(∑ j,X i j*β j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    rw [hh]
    ring
  simp_rw [hx,mul_pow,←mul_sum]
  unfold sourceProxy
  ring

theorem actual_HT_two_sided_tail (hn : 0 < n) (X : Fin n→Fin d→ℝ) (φ ξ : ℝ)
    (hφ : 0<φ) (hφ1 : φ<1) (hξ : 0<ξ)
    (hX : ∀ i,∑ j,(X i j)^2≤ξ^2)
    (π y₁ y₀ : Vec n) (hπ : ∀ i,0<π i ∧ π i<1) (k : ℤ) (hk : ∑ i,π i=(k:ℝ))
    (q : Equiv.Perm (Fin n) → ℝ) (hq : ∀ p,0≤q p) (hsum : ∑ p,q p=1)
    (r a : ℝ) (hr : 0<r) (β : Fin d→ℝ) (hV : 0 < sourceProxy X φ ξ π y₁ y₀ a β) :
    mixedExpect X φ ξ (initProp π) q
      (fun w => if r ≤ |(n:ℝ)*(sourceHT π y₁ y₀ w-sourceATE y₁ y₀)| then 1 else 0) ≤
      2*Real.exp (-r^2/(2*sourceProxy X φ ξ π y₁ y₀ a β)) := by
  let V := sourceProxy X φ ξ π y₁ y₀ a β
  let t := r/V
  have ht : 0<t := div_pos hr hV
  let f : Vec n → ℝ := fun w=>(n:ℝ)*(sourceHT π y₁ y₀ w-sourceATE y₁ y₀)
  have hpoint (w : Vec n) : (if r≤|f w| then (1:ℝ) else 0) ≤
      Real.exp (-t*r)*Real.exp (t*f w)+Real.exp (-t*r)*Real.exp (-t*f w) := by
    by_cases hw : r≤|f w|
    · rw [if_pos hw]
      by_cases hf : 0≤f w
      · rw [abs_of_nonneg hf] at hw
        have hh : 1≤Real.exp (-t*r)*Real.exp (t*f w) := by
          rw [←Real.exp_add]
          apply Real.one_le_exp_iff.mpr
          nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hw)]
        exact hh.trans (le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
      · rw [abs_of_nonpos (le_of_not_ge hf)] at hw
        have hh : 1≤Real.exp (-t*r)*Real.exp (-t*f w) := by
          rw [←Real.exp_add]
          apply Real.one_le_exp_iff.mpr
          nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hw)]
        exact hh.trans (le_add_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
    · rw [if_neg hw]
      positivity
  change mixedExpect X φ ξ (initProp π) q (fun w=>if r≤|f w| then 1 else 0) ≤ _
  apply (mixed_mono X φ ξ (initProp π) q hq _ _ hpoint).trans
  rw [mixed_add,mixed_const_mul,mixed_const_mul]
  have hm₁ := sourceHT_scaled_mgf hn X φ ξ hφ hφ1 hξ hX π y₁ y₀ hπ k hk q hq hsum t a β
  have hm₂ := sourceHT_scaled_mgf hn X φ ξ hφ hφ1 hξ hX π y₁ y₀ hπ k hk q hq hsum (-t) a β
  have he₁ (w : Vec n) : t*f w=t*(n:ℝ)*(sourceHT π y₁ y₀ w-sourceATE y₁ y₀) := by dsimp [f]; ring
  have he₂ (w : Vec n) : -t*f w=(-t)*(n:ℝ)*(sourceHT π y₁ y₀ w-sourceATE y₁ y₀) := by dsimp [f]; ring
  simp_rw [he₁, he₂]
  have hsumle := add_le_add
    (mul_le_mul_of_nonneg_left hm₁ (Real.exp_nonneg (-t*r)))
    (mul_le_mul_of_nonneg_left hm₂ (Real.exp_nonneg (-t*r)))
  apply hsumle.trans_eq
  rw [neg_sq,←Real.exp_add]
  have he : -t*r+t^2*sourceProxy X φ ξ π y₁ y₀ a β/2 =
      -r^2/(2*sourceProxy X φ ξ π y₁ y₀ a β) := by
    change -t*r+t^2*V/2 = -r^2/(2*V)
    dsimp [t]
    field_simp [hV.ne']
    ring
  rw [he]
  ring

#print axioms sourceHT_scaled_mgf
#print axioms actual_HT_two_sided_tail
end
end SpielmanGSWBalanced
