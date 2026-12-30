import SpielmanGSWBalancedRandomPriority
namespace SpielmanGSWBalanced
open Finset SpielmanGSWGeneral
noncomputable section
variable {n d : ℕ}

def initProp (π : Vec n) : Vec n := fun i => 2*π i-1

def sourceHT (π y₁ y₀ w : Vec n) : ℝ :=
  (∑ i, ((w i+1)/2*y₁ i/π i-(1-w i)/2*y₀ i/(1-π i)))/(n:ℝ)

def sourceATE (y₁ y₀ : Vec n) : ℝ := (∑ i, (y₁ i-y₀ i))/(n:ℝ)

def sourceμ (π y₁ y₀ : Vec n) : Vec n :=
  fun i => y₁ i/(2*π i)+y₀ i/(2*(1-π i))

theorem source_ht_error (π y₁ y₀ w : Vec n) (hπ : ∀ i, 0<π i ∧ π i<1) :
    sourceHT π y₁ y₀ w-sourceATE y₁ y₀ =
      (∑ i, sourceμ π y₁ y₀ i*(w i-initProp π i))/(n:ℝ) := by
  unfold sourceHT sourceATE
  rw [←sub_div,←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  have hp : π i ≠ 0 := (hπ i).1.ne'
  have hq : 1-π i ≠ 0 := (sub_pos.mpr (hπ i).2).ne'
  unfold sourceμ initProp
  field_simp
  ring

theorem init_bounded (π : Vec n) (hπ : ∀ i, 0<π i ∧ π i<1) : bounded (initProp π) := by
  intro i
  unfold initProp
  exact abs_le.mpr ⟨by linarith [(hπ i).1],by linarith [(hπ i).2]⟩

theorem init_integer (π : Vec n) (k : ℤ) (hk : ∑ i, π i = (k:ℝ)) :
    integerCount (initProp π) := by
  refine ⟨k,?_⟩
  simp_rw [initProp,show ∀ x : ℝ, (2*x-1+1)/2=x by intro x; ring]
  exact hk

theorem sourceHT_mgf (hn : 0 < n) (X : Fin n→Fin d→ℝ) (φ ξ : ℝ)
    (hφ : 0<φ) (hφ1 : φ<1) (hξ : 0<ξ)
    (hX : ∀ i,∑ j,(X i j)^2≤ξ^2)
    (π y₁ y₀ : Vec n) (hπ : ∀ i,0<π i ∧ π i<1) (k : ℤ) (hk : ∑ i,π i=(k:ℝ))
    (q : Equiv.Perm (Fin n) → ℝ) (hq : ∀ p,0≤q p) (hsum : ∑ p,q p=1)
    (t a : ℝ) (β : Fin d→ℝ) :
    mixedExpect X φ ξ (initProp π) q
      (fun w => Real.exp (t*(n:ℝ)*(sourceHT π y₁ y₀ w-sourceATE y₁ y₀))) ≤
      Real.exp ((4-2*φ)*((∑ i,(t*sourceμ π y₁ y₀ i-t*a-∑ j,X i j*(t*β j))^2)/φ+
          ξ^2/(1-φ)*(∑ j,(t*β j)^2))/2) := by
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have he (w : Vec n) : t*(n:ℝ)*(sourceHT π y₁ y₀ w-sourceATE y₁ y₀) =
      ∑ i, (t*sourceμ π y₁ y₀ i)*(w i-initProp π i) := by
    rw [source_ht_error π y₁ y₀ w hπ]
    calc
      _ = t*(∑ i, sourceμ π y₁ y₀ i*(w i-initProp π i)) := by field_simp
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
  simp_rw [he]
  exact mixed_mgf_bound X φ ξ hφ hφ1 hξ hX (initProp π) (init_bounded π hπ)
    (init_integer π k hk) (fun i => t*sourceμ π y₁ y₀ i) (t*a) (fun j => t*β j) q hq hsum

#print axioms source_ht_error
#print axioms sourceHT_mgf
end
end SpielmanGSWBalanced
