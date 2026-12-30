module

public import Vu.StubbornSlackClassCount
public import Vu.StubbornShellSelection
public import Vu.StubbornEightFiber
public import Vu.StubbornFarMoment

@[expose] public section

/-! Assumption-free finite class assembly for the stubbornness argument.
The eight-base compression scheme is now explicitly constructed and
kernel-checked. Each integer grid point selects its shell, exact rank,
density loss, and encoded rank; small shells are partitioned into a
polynomial number of classes with certified normalized moment bounds. -/
namespace Vu.StubbornClassAssembly

open Module Finset
open scoped BigOperators
open Vu.StubbornSlackEncoding
open Vu.StubbornSlackClassCount
open Vu.StubbornShellSelection
open Vu.StubbornSubspaceEntropy
open Vu.StubbornEightFiber
noncomputable section

variable {k : ℕ}

theorem actual_denseSignSubspaces_card (n r u : ℕ) (hr : r ≤ n) :
    (denseSignSubspacesIn n r u).card ≤ 2^(entropyExponent8 n r u) :=
  denseSignSubspacesIn_card8 (eightCompressionScheme r) n u hr

def selectedRadius (hk : 0 < k) (t : Fin k → ℤ) : ℤ :=
  shellRadius k (selectedShell hk t)

def selectedBits (hk : 0 < k) (t : Fin k → ℤ) : ℕ :=
  slackBits k (selectedShell hk t)

def selectedRank (hk : 0 < k) (t : Fin k → ℤ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (relationSet t (selectedRadius hk t)))

def selectedLoss (hk : 0 < k) (t : Fin k → ℤ) : ℕ :=
  Classical.choose (relation_dyadic_density_loss t (selectedRadius hk t)
    (selectedShell_card_pos hk t))

theorem selectedLoss_spec (hk : 0 < k) (t : Fin k → ℤ) :
    selectedLoss hk t ≤ selectedRank hk t ∧
      Fintype.card (relationWords t (selectedRadius hk t)) ≤
        2^(selectedRank hk t-selectedLoss hk t) ∧
      2^(selectedRank hk t-selectedLoss hk t) <
        2*Fintype.card (relationWords t (selectedRadius hk t)) :=
  Classical.choose_spec (relation_dyadic_density_loss t (selectedRadius hk t)
    (selectedShell_card_pos hk t))

def selectedAugRank (hk : 0 < k) (t : Fin k → ℤ) : ℕ :=
  Module.finrank ℝ (codedSpan (selectedBits hk t) t (selectedRadius hk t))

theorem selectedRank_le (hk : 0 < k) (t : Fin k → ℤ) :
    selectedRank hk t ≤ k := by
  have h := Submodule.finrank_le (Submodule.span ℝ (relationSet t (selectedRadius hk t)))
  simpa [selectedRank] using h

theorem selectedAugRank_bounds (hk : 0 < k) (t : Fin k → ℤ) :
    selectedRank hk t ≤ selectedAugRank hk t ∧
      selectedAugRank hk t ≤ selectedRank hk t + (selectedBits hk t+2) :=
  coded_rank_bounds _ _ _ (shellRadius_lt_slack k (selectedShell hk t))

theorem selectedAugRank_le_ambient (hk : 0 < k) (t : Fin k → ℤ) :
    selectedAugRank hk t ≤ k+(selectedBits hk t+2) := by
  exact (selectedAugRank_bounds hk t).2.trans (Nat.add_le_add_right (selectedRank_le hk t) _)

def slackLengthMax (k : ℕ) : ℕ := Nat.clog 2 k + 4*k + 3

theorem selectedLength_le_max (hk : 0 < k) (t : Fin k → ℤ)
    (hj : selectedShell hk t < 4*k) :
    selectedBits hk t+2 ≤ slackLengthMax k := by
  have h := slack_length_le hk (selectedShell hk t)
  unfold selectedBits slackLengthMax
  omega

def classJ {Lmax : ℕ} (c : ClassLabel k Lmax) : ℕ := c.1
def classR {Lmax : ℕ} (c : ClassLabel k Lmax) : ℕ := c.2.1
def classU {Lmax : ℕ} (c : ClassLabel k Lmax) : ℕ := c.2.2.1
def classAugRank {Lmax : ℕ} (c : ClassLabel k Lmax) : ℕ := c.2.2.2

def smallClassLabel (hk : 0 < k) (t : Fin k → ℤ)
    (hj : selectedShell hk t < 4*k) : ClassLabel k (slackLengthMax k) :=
  (⟨selectedShell hk t, hj⟩,
   ⟨selectedRank hk t, Nat.lt_succ_of_le (selectedRank_le hk t)⟩,
   ⟨selectedLoss hk t, Nat.lt_succ_of_le ((selectedLoss_spec hk t).1.trans (selectedRank_le hk t))⟩,
   ⟨selectedAugRank hk t, Nat.lt_succ_of_le
      ((selectedAugRank_le_ambient hk t).trans (Nat.add_le_add_left (selectedLength_le_max hk t hj) k))⟩)

def gridClassLabel (hk : 0 < k) (t : Fin k → ℤ) : ClassLabel k (slackLengthMax k) :=
  if hj : selectedShell hk t < 4*k then smallClassLabel hk t hj
  else (⟨0, by omega⟩,⟨0, by omega⟩,⟨0, by omega⟩,⟨0, by omega⟩)

theorem gridClassLabel_spec (hk : 0 < k) (t : Fin k → ℤ)
    (hj : selectedShell hk t < 4*k) :
    classJ (gridClassLabel hk t) = selectedShell hk t ∧
    classR (gridClassLabel hk t) = selectedRank hk t ∧
    classU (gridClassLabel hk t) = selectedLoss hk t ∧
    classAugRank (gridClassLabel hk t) = selectedAugRank hk t := by
  simp [gridClassLabel, hj, smallClassLabel, classJ, classR, classU, classAugRank]

/-- Kernel factor with its actual selected rank and density class. -/
def gridKernelFactor (hk : 0 < k) (c : ℝ) (t : Fin k → ℤ) : ℝ :=
  kernelConstant c / ((2:ℝ)^((k-selectedRank hk t)+selectedLoss hk t)*
    (Real.sqrt 2)^(selectedShell hk t))

theorem selected_grid_kernel_product {n : ℕ} (hk : 0 < k)
    (N c : ℝ) (hN : 0 < N) (hc : 0 < c) (l z : Fin n → ℝ) (hL : ∀ i, c*N ≤ z i-l i)
    (t : Fin k → ℤ) (theta : Fin k → ℝ)
    (hcell : ∀ i, |theta i-(1/(N*(k:ℝ)))*(t i:ℝ)| ≤ (1/(N*(k:ℝ)))/2) :
    (∏ i, ‖Vu.StubbornSincExpansion.uniformInterval (l i) (z i)
      (fun x => ∏ j, (Real.cos (x*theta j):ℂ))‖) ≤ (gridKernelFactor hk c t)^n :=
  selected_kernel_class_product hk N c hN hc l z hL t theta hcell
    (selectedRank hk t) (selectedLoss hk t) (selectedLoss_spec hk t).1
    (selectedRank_le hk t) (selectedLoss_spec hk t).2.1

def classMajorant (n : ℕ) (N s C Cker : ℝ) (label : ClassLabel k (slackLengthMax k)) : ℝ :=
  let j := classJ label
  let r := classR label
  let u := classU label
  let r' := classAugRank label
  C*(8:ℝ)^(k-r)*
    (2:ℝ)^(entropyExponent8 (k+(slackBits k j+2)) r' (u+1+r'-r))*
    (N/(2:ℝ)^n)^(k-r)*(s/(k:ℝ))^r*
    (Cker/((2:ℝ)^u*(Real.sqrt 2)^j))^n

/-- Actual finite small-shell sum, after the local grid-cell integral and
uniform kernel factors have been bounded. No abstract compression
scheme, class assignment, or class entropy hypothesis remains. -/
theorem small_shell_finite_sum (hk : 0 < k)
    (S : Finset (Fin k → ℤ)) (hsmall : ∀ t ∈ S, selectedShell hk t < 4*k)
    (n : ℕ) (N s C c B : ℝ) (hN : 0 < N) (hs : 0 < s) (hC : 0 ≤ C)
    (hc : 0 < c) (hB : 0 ≤ B) (hscale : s/(N*(k:ℝ)) ≤ 1)
    (mass : (Fin k → ℤ) → ℝ)
    (hmass : ∀ t ∈ S, mass t ≤
      C*(1/(N*(k:ℝ)))^k*(gridKernelFactor hk c t)^n*
        (∏ i, Vu.StubbornGaussianBlocks.g (s/(N*(k:ℝ))) (t i).natAbs))
    (hMajor : ∀ t ∈ S, classMajorant n N s C (kernelConstant c) (gridClassLabel hk t) ≤ B) :
    (N*s)^k*(∑ t ∈ S, mass t) ≤
      ((4*k)*(k+1)*(k+1)*(k+slackLengthMax k+1):ℕ)*B := by
  classical
  let label := gridClassLabel hk
  have hClass (a : ClassLabel k (slackLengthMax k)) :
      (∑ t ∈ S.filter (fun t => label t = a), (N*s)^k*mass t) ≤ B := by
    let T := S.filter (fun t => label t = a)
    let j := classJ a
    let r := classR a
    let u := classU a
    let r' := classAugRank a
    let m := slackBits k j
    let R := shellRadius k j
    have hspec (t : Fin k → ℤ) (ht : t ∈ T) :
        selectedShell hk t = j ∧ selectedRank hk t = r ∧
        selectedLoss hk t = u ∧ selectedAugRank hk t = r' := by
      obtain ⟨htS,hte⟩ := Finset.mem_filter.mp ht
      have he := gridClassLabel_spec hk t (hsmall t htS)
      change gridClassLabel hk t = a at hte
      rw [hte] at he
      exact ⟨he.1.symm,he.2.1.symm,he.2.2.1.symm,he.2.2.2.symm⟩
    by_cases hne : T.Nonempty
    · obtain ⟨t₀,ht₀⟩ := hne
      obtain ⟨hj₀,hr₀,hu₀,hr'₀⟩ := hspec t₀ ht₀
      have hrk : r ≤ k := hr₀ ▸ selectedRank_le hk t₀
      have hrr : r ≤ r' := by
        rw [← hr₀,← hr'₀]
        exact (selectedAugRank_bounds hk t₀).1
      have hmr : selectedBits hk t₀ = m := by simp [selectedBits,hj₀,m]
      have hr'k : r' ≤ k+(m+2) := by
        rw [← hr'₀,← hmr]
        exact selectedAugRank_le_ambient hk t₀
      have hrT (t : Fin k → ℤ) (ht : t ∈ T) :
          Module.finrank ℝ (Submodule.span ℝ (relationSet t R)) = r := by
        obtain ⟨hj, hr, _, _⟩ := hspec t ht
        unfold selectedRank selectedRadius at hr
        rw [hj] at hr
        exact hr
      have hr'T (t : Fin k → ℤ) (ht : t ∈ T) :
          Module.finrank ℝ (codedSpan m t R) = r' := by
        obtain ⟨hj, _, _, hr'⟩ := hspec t ht
        unfold selectedAugRank selectedBits selectedRadius at hr'
        rw [hj] at hr'
        exact hr'
      have hlo (t : Fin k → ℤ) (ht : t ∈ T) :
          2^(r-u) < 2*Fintype.card (relationWords t R) := by
        obtain ⟨hj,hr,hu,_⟩ := hspec t ht
        simpa [selectedRadius,hj,hr,hu,R] using (selectedLoss_spec hk t).2.2
      have hm (t : Fin k → ℤ) (ht : t ∈ T) : mass t ≤
          C*(1/(N*(k:ℝ)))^k*(kernelConstant c/((2:ℝ)^((k-r)+u)*(Real.sqrt 2)^j))^n*
            (∏ i, Vu.StubbornGaussianBlocks.g (s/(N*(k:ℝ))) (t i).natAbs) := by
        obtain ⟨hj,hr,hu,_⟩ := hspec t ht
        simpa [gridKernelFactor,hj,hr,hu] using hmass t (Finset.mem_filter.mp ht).1
      have hnorm := normalized_slack_class_count (eightCompressionScheme r') m R
        (shellRadius_lt_slack k j) hr'k hrr hrk hk T hrT hr'T hlo
        n j N s C (kernelConstant c) hN hs hC (kernelConstant_nonneg c hc) hscale mass hm
      have hmaj : classMajorant n N s C (kernelConstant c) a ≤ B := by
        have he := (Finset.mem_filter.mp ht₀).2
        exact he ▸ hMajor t₀ (Finset.mem_filter.mp ht₀).1
      change (∑ t ∈ T, (N*s)^k*mass t) ≤ B
      rw [← Finset.mul_sum]
      exact hnorm.trans hmaj
    · change (∑ t ∈ T, (N*s)^k*mass t) ≤ B
      rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
      exact hB
  have h := finite_class_union_bound k (slackLengthMax k) S label
    (fun t => (N*s)^k*mass t) B hClass
  rw [← Finset.mul_sum] at h
  exact h

/-- Exact product representation of the Gaussian lattice weight. -/
theorem grid_weight_eq_exp (a : ℝ) (t : Fin k → ℤ) :
    (∏ i, Vu.StubbornGaussianBlocks.g a (t i).natAbs) =
      Real.exp (-(a^2)*(∑ i, (t i:ℝ)^2)) := by
  simp only [Vu.StubbornGaussianBlocks.g]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have habs : ((t i).natAbs:ℝ) = |(t i:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  rw [habs,mul_pow,sq_abs]
  ring

theorem phaseWeight_norm_le (a b cutoff θ : ℝ) :
    ‖Vu.StubbornFarMoment.phaseWeight a b cutoff θ‖ ≤ Real.exp (-b*θ^2) := by
  by_cases hc : cutoff < |θ|
  · have hphase : (Complex.I*(a:ℂ)*(θ:ℂ)).re = 0 := by simp [Complex.mul_re]
    have hGauss : (-(b:ℂ)*(θ:ℂ)^2).re = -b*θ^2 := by
      simp [Complex.mul_re,pow_two]
    rw [Vu.StubbornFarMoment.phaseWeight,if_pos hc,norm_mul,Complex.norm_exp,
      Complex.norm_exp,hphase,hGauss,Real.exp_zero,one_mul]
  · rw [Vu.StubbornFarMoment.phaseWeight,if_neg hc,norm_zero]
    positivity

theorem phaseWeight_product_le (a b cutoff : ℝ) (theta : Fin k → ℝ) :
    (∏ j, ‖Vu.StubbornFarMoment.phaseWeight a b cutoff (theta j)‖) ≤
      Real.exp (-b*(∑ j, theta j^2)) := by
  calc
    _ ≤ ∏ j, Real.exp (-b*(theta j)^2) :=
      Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => phaseWeight_norm_le ..)
    _ = _ := by rw [← Real.exp_sum,← Finset.mul_sum]

theorem phaseWeight_cell_product_le (a b cutoff s h : ℝ) (hb : 2*s^2 ≤ b)
    (hh : 0 ≤ h) (t : Fin k → ℤ) (theta : Fin k → ℝ)
    (hcell : ∀ i, |theta i-h*(t i:ℝ)| ≤ h/2) :
    (∏ j, ‖Vu.StubbornFarMoment.phaseWeight a b cutoff (theta j)‖) ≤
      Real.exp (b*(k:ℝ)*h^2/4) * (∏ i, Vu.StubbornGaussianBlocks.g (s*h) (t i).natAbs) := by
  have hbnonneg : 0 ≤ b := (by positivity : 0 ≤ 2*s^2).trans hb
  have hsquare := Vu.StubbornGridCell.cell_square_bound h hh theta t hcell
  have hmul := mul_le_mul_of_nonneg_left hsquare hbnonneg
  calc
    _ ≤ Real.exp (-b*(∑ j, theta j^2)) := phaseWeight_product_le a b cutoff theta
    _ ≤ Real.exp (b*(k:ℝ)*h^2/4)*Real.exp (-b*h^2/2*(∑ i, (t i:ℝ)^2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hmul]
    _ ≤ Real.exp (b*(k:ℝ)*h^2/4)*Real.exp (-(s*h)^2*(∑ i, (t i:ℝ)^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hpos : 0 ≤ h^2*(∑ i, (t i:ℝ)^2) := by positivity
      have hm := mul_le_mul_of_nonneg_right hb hpos
      nlinarith
    _ = _ := by rw [grid_weight_eq_exp]

/-- The exact integrand on the right of UniformBoxes.uniform_box_far_moment. -/
def farIntegrand {n : ℕ} (a b cutoff : ℝ) (l z : Fin n → ℝ) (theta : Fin k → ℝ) : ℝ :=
  (∏ j, ‖Vu.StubbornFarMoment.phaseWeight a b cutoff (theta j)‖) *
    ∏ i, ‖Vu.StubbornSincExpansion.uniformInterval (l i) (z i)
      (fun x => ∏ j, (Real.cos (x*theta j):ℂ))‖

/-- Pointwise cell majorant in exactly the convention of UniformBoxes.
The Gaussian scale s can be any positive number with 2 s² ≤ b. -/
theorem actual_far_integrand_cell_bound {n : ℕ} (hk : 0 < k)
    (a b cutoff N c s : ℝ) (hN : 0 < N) (hc : 0 < c) (hb : 2*s^2 ≤ b)
    (l z : Fin n → ℝ) (hL : ∀ i, c*N ≤ z i-l i)
    (t : Fin k → ℤ) (theta : Fin k → ℝ)
    (hcell : ∀ i, |theta i-(1/(N*(k:ℝ)))*(t i:ℝ)| ≤ (1/(N*(k:ℝ)))/2) :
    farIntegrand a b cutoff l z theta ≤
      Real.exp (b*(k:ℝ)*(1/(N*(k:ℝ)))^2/4) * (gridKernelFactor hk c t)^n *
        (∏ i, Vu.StubbornGaussianBlocks.g (s/(N*(k:ℝ))) (t i).natAbs) := by
  let h : ℝ := 1/(N*(k:ℝ))
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hphase := phaseWeight_cell_product_le a b cutoff s h hb hh t theta hcell
  have hkernel := selected_grid_kernel_product hk N c hN hc l z hL t theta hcell
  have hscale : s*h = s/(N*(k:ℝ)) := by dsimp [h]; ring
  rw [hscale] at hphase
  unfold farIntegrand
  calc
    _ ≤ (Real.exp (b*(k:ℝ)*h^2/4)*
      (∏ i, Vu.StubbornGaussianBlocks.g (s/(N*(k:ℝ))) (t i).natAbs)) *
        (gridKernelFactor hk c t)^n :=
      mul_le_mul hphase hkernel (by positivity)
        (mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ => Real.exp_nonneg _))
    _ = _ := by dsimp [h]; ring

/-- On an extreme selected shell, the pointwise integrand admits the
global Gaussian majorant, so no entropy or cell volume overhead is
needed for its integral. -/
theorem actual_far_integrand_extreme_bound {n : ℕ} (hk : 0 < k)
    (a b cutoff N c : ℝ) (hN : 0 < N) (hc : 0 < c)
    (l z : Fin n → ℝ) (hL : ∀ i, c*N ≤ z i-l i)
    (t : Fin k → ℤ) (theta : Fin k → ℝ)
    (hcell : ∀ i, |theta i-(1/(N*(k:ℝ)))*(t i:ℝ)| ≤ (1/(N*(k:ℝ)))/2)
    (hj : 4*k ≤ selectedShell hk t) :
    farIntegrand a b cutoff l z theta ≤
      Real.exp (-b*(∑ j, theta j^2)) * (kernelConstant c/(2:ℝ)^(2*k))^n := by
  unfold farIntegrand
  exact mul_le_mul (phaseWeight_product_le a b cutoff theta)
    (selected_kernel_extreme_product hk N c hN hc l z hL t theta hcell hj)
    (by positivity) (Real.exp_nonneg _)

#print axioms actual_denseSignSubspaces_card
#print axioms selectedLoss_spec
#print axioms selectedAugRank_bounds
#print axioms gridClassLabel_spec
#print axioms selected_grid_kernel_product
#print axioms small_shell_finite_sum
#print axioms grid_weight_eq_exp
#print axioms phaseWeight_cell_product_le
#print axioms actual_far_integrand_cell_bound
#print axioms actual_far_integrand_extreme_bound

end
end Vu.StubbornClassAssembly
