import Mathlib.Tactic
import Mathlib.Algebra.Order.Chebyshev
open Finset Complex
namespace FFCPolar
noncomputable section

/-- Complex Cauchy estimate for a finite sum of reciprocals. -/
theorem normSq_sum_le {m : ℕ} (u : Fin m → ℂ) :
    normSq (∑i,u i) ≤ (m:ℝ)* ∑i,normSq (u i) := by
  have r := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i => (u i).re)
  have h := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i => (u i).im)
  simp only [card_univ,Fintype.card_fin] at r h
  simp only [normSq_apply,Complex.re_sum,Complex.im_sum,sum_add_distrib,←pow_two]
  linarith

/-- If a univariate fiber has m roots rᵢ in the closed lower half-plane,
splitting one of n≥m polarization slots does not introduce an upper-half-plane
zero: z−n/(Σ 1/(z−rᵢ)) has nonpositive imaginary part. -/
theorem split_boundary {m n : ℕ} (hm : 0<m) (hmn : m≤n) {z : ℂ} (hz : 0<z.im)
    (r : Fin m → ℂ) (hr : ∀ i, (r i).im≤0) :
    (∑i,(z-r i)⁻¹)≠0 ∧ (z-(n:ℂ)/(∑i,(z-r i)⁻¹)).im≤0 := by
  let u := fun i : Fin m => (z-r i)⁻¹
  let T := ∑ i,u i
  have hden (i : Fin m) : z-r i≠0 := by
    intro h
    have h' := congrArg Complex.im h
    simp only [Complex.sub_im,Complex.zero_im] at h'
    linarith [hr i]
  have hinv (i : Fin m) : z.im*normSq (u i)≤-(u i).im := by
    dsimp [u]
    rw [normSq_inv,Complex.inv_im,neg_div,neg_neg,Complex.sub_im]
    rw [←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith [hr i]) (normSq_nonneg _)
  have hsum := sum_le_sum (s:=univ) (fun i _ => hinv i)
  simp only [←mul_sum,sum_neg_distrib,←Complex.im_sum] at hsum
  change z.im*(∑i,normSq (u i))≤-T.im at hsum
  have hnormsum : 0<∑ i,normSq (u i) := by
    apply sum_pos (fun i _ => normSq_pos.mpr (inv_ne_zero (hden i)))
    exact ⟨⟨0,hm⟩,mem_univ _⟩
  have him : T.im<0 := by linarith [mul_pos hz hnormsum]
  have hT : T≠0 := by intro h; rw [h] at him; simpa using him
  refine ⟨hT,?_⟩
  change (z-(n:ℂ)/T).im≤0
  have hcs := normSq_sum_le u
  change normSq T≤(m:ℝ)*∑i,normSq (u i) at hcs
  have mn : (m:ℝ)≤n := by exact_mod_cast hmn
  have hcs' := hcs.trans (mul_le_mul_of_nonneg_right mn hnormsum.le)
  have hN := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α:=ℝ) n)
  have hzN := mul_le_mul_of_nonneg_left hcs' hz.le
  rw [Complex.sub_im,Complex.div_im]
  simp only [Complex.natCast_im,Complex.natCast_re,zero_mul,zero_div,zero_sub,sub_neg_eq_add]
  have he : ((n:ℝ)*T.im)/normSq T ≤ -z.im := by
    apply (div_le_iff₀ (normSq_pos.mpr hT)).mpr
    nlinarith only [hN,hzN]
  linarith

#print axioms split_boundary
end
end FFCPolar
