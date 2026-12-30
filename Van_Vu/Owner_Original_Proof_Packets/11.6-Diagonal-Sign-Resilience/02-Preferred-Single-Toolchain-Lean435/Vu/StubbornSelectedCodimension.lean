module

public import Vu.StubbornClassAssembly
public import Vu.StubbornAxisQuotient

@[expose] public section

/-! Actual selected shell/density loss meets the verified far-relation
codimension theorem. In particular the bounded-loss grid classes at far
frequencies have r≤d+18·4^(T+1). -/
namespace Vu.StubbornSelectedCodimension

open Module Finset
open scoped BigOperators
open Vu.StubbornSlackEncoding
open Vu.StubbornShellSelection
open Vu.StubbornClassAssembly
open Vu.StubbornLittlewoodOfford
noncomputable section

variable {k : ℕ}

theorem cast_residual_eq_signSum (t : Fin k → ℤ) (b : Fin k → Bool) :
    (Vu.StubbornSlackEncoding.residual t b : ℝ) = signSum (fun i => (t i:ℝ)) b := by
  unfold Vu.StubbornSlackEncoding.residual signSum
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  cases hb : b i <;> simp [hb,signZ,signVal]

theorem signR_eq_signVal (b : Bool) : signR b = signVal b := by
  cases b <;> norm_num [signR,signZ,signVal]

theorem relationWords_card_filter (t : Fin k → ℤ) (R : ℤ) :
    ((Finset.univ : Finset (Fin k → Bool)).filter
        (fun b => |Vu.StubbornSlackEncoding.residual t b| ≤ R)).card =
      Fintype.card (relationWords t R) := by
  classical
  exact (Fintype.card_subtype (fun b : Fin k → Bool =>
    |Vu.StubbornSlackEncoding.residual t b| ≤ R)).symm

/-- The exact dyadic cardinality selected by the first-shell maximum
delivers the density needed by far_dense_relation_bound. -/
theorem selected_relation_rank_le_codim (hk : 0 < k) (t : Fin k → ℤ)
    (hfar : ∀ i, (selectedRadius hk t : ℝ) < |(t i:ℝ)|) :
    selectedRank hk t ≤ k-selectedRank hk t + 18*4^(selectedLoss hk t+1) := by
  classical
  let R := selectedRadius hk t
  let r := selectedRank hk t
  let u := selectedLoss hk t
  let U := Submodule.span ℝ (relationSet t R)
  let V := (Finset.univ : Finset (Fin k → Bool)).filter (fun b =>
    |Vu.StubbornSlackEncoding.residual t b| ≤ R)
  have hR : 0 ≤ (R:ℝ) := by
    dsimp [R,selectedRadius,shellRadius]
    positivity
  have hV (b : Fin k → Bool) (hb : b ∈ V) : signVector b ∈ U := by
    apply Submodule.subset_span
    have hb' := (Finset.mem_filter.mp hb).2
    refine ⟨⟨b,hb'⟩, ?_⟩
    funext i
    exact signR_eq_signVal (b i)
  have hwindow (b : Fin k → Bool) (hb : b ∈ V) :
      |signSum (fun i => (t i : ℝ)) b| ≤ (R:ℝ) := by
    rw [← cast_residual_eq_signSum]
    exact_mod_cast (Finset.mem_filter.mp hb).2
  have hd := selectedLoss_spec hk t
  change u ≤ r ∧ Fintype.card (relationWords t R) ≤ 2^(r-u) ∧
    2^(r-u) < 2*Fintype.card (relationWords t R) at hd
  have hCard : V.card = Fintype.card (relationWords t R) := relationWords_card_filter t R
  have hLow : 2^(r-u) < 2*V.card := hCard ▸ hd.2.2
  have hpow : 2^r = 2^(r-u)*2^u := by
    conv_lhs => rw [show r = (r-u)+u by omega,pow_add]
  have hDense : 2^(Module.finrank ℝ U) ≤ 2^(u+1)*V.card := by
    change 2^r ≤ _
    calc
      _ = 2^(r-u)*2^u := hpow
      _ ≤ (2*V.card)*2^u := Nat.mul_le_mul_right _ hLow.le
      _ = _ := by rw [pow_succ]; ring
  have h := Vu.StubbornAxisQuotient.far_dense_relation_bound U V
    (fun i => (t i:ℝ)) (R:ℝ) hR (u+1) hV hwindow hfar hDense
  have hdim := U.finrank_quotient_add_finrank
  have hdim' : Module.finrank ℝ ((Fin k → ℝ) ⧸ U) + r = k := by
    simpa [U,r,selectedRank] using hdim
  have hcodim : Module.finrank ℝ ((Fin k → ℝ) ⧸ U) = k-r := by omega
  rw [hcodim] at h
  change r ≤ k-r+18*4^(u+1)
  omega

/-- Far-cell geometry: a coordinate whose absolute frequency exceeds
A/N, where A≥2^T+1, has integer grid coordinate exceeding R_j whenever
j≤T. -/
theorem far_cell_coords_exceed_shell (hk : 0 < k) (N A : ℝ) (hN : 0 < N)
    (T : ℕ) (hA : (2:ℝ)^T+1 ≤ A) (t : Fin k → ℤ) (theta : Fin k → ℝ)
    (hcell : ∀ i, |theta i-(1/(N*(k:ℝ)))*(t i:ℝ)| ≤ (1/(N*(k:ℝ)))/2)
    (hfar : ∀ i, A/N < |theta i|) (hj : selectedShell hk t ≤ T) :
    ∀ i, (selectedRadius hk t : ℝ) < |(t i:ℝ)| := by
  let h : ℝ := 1/(N*(k:ℝ))
  have hh : 0 < h := by dsimp [h]; positivity
  have hkR : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hRad : (selectedRadius hk t : ℝ) ≤ (k:ℝ)*(2:ℝ)^T := by
    unfold selectedRadius shellRadius
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
  intro i
  have htri : |theta i| ≤ h/2+h*|(t i:ℝ)| := by
    have he := abs_add_le (theta i-h*(t i:ℝ)) (h*(t i:ℝ))
    rw [sub_add_cancel,abs_mul,abs_of_nonneg hh.le] at he
    have hhcell : |theta i-h*(t i:ℝ)| ≤ h/2 := hcell i
    linarith only [he,hhcell]
  have hbound := mul_lt_mul_of_pos_right ((hfar i).trans_le htri)
    (by positivity : 0 < N*(k:ℝ))
  have h1 : (A/N)*(N*(k:ℝ)) = A*(k:ℝ) := by field_simp <;> ring
  have h2 : (h/2+h*|(t i:ℝ)|)*(N*(k:ℝ)) = 1/2+|(t i:ℝ)| := by
    dsimp [h]
    field_simp
  rw [h1,h2] at hbound
  have hA' := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (k:ℝ))
  exact hRad.trans_lt (by nlinarith)

/-- The actual selected rank in any far, bounded-loss grid cell. -/
theorem selected_bounded_loss_rank (hk : 0 < k) (N A : ℝ) (hN : 0 < N)
    (T : ℕ) (hA : (2:ℝ)^T+1 ≤ A) (t : Fin k → ℤ) (theta : Fin k → ℝ)
    (hcell : ∀ i, |theta i-(1/(N*(k:ℝ)))*(t i:ℝ)| ≤ (1/(N*(k:ℝ)))/2)
    (hfar : ∀ i, A/N < |theta i|)
    (hsmall : selectedLoss hk t + selectedShell hk t ≤ T) :
    selectedRank hk t ≤ k-selectedRank hk t + 18*4^(T+1) := by
  have h := selected_relation_rank_le_codim hk t
    (far_cell_coords_exceed_shell hk N A hN T hA t theta hcell hfar (by omega))
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 18
    (Nat.pow_le_pow_right (by decide) (by omega))) _)

#print axioms cast_residual_eq_signSum
#print axioms selected_relation_rank_le_codim
#print axioms far_cell_coords_exceed_shell
#print axioms selected_bounded_loss_rank

end
end Vu.StubbornSelectedCodimension
