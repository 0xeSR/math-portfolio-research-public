import QRRebuildSpectral
open scoped RealInnerProductSpace
namespace QRRebuild
noncomputable section
variable {ι : Type*} [Fintype ι]

def accum (Q : ℕ → E ι ≃ₗᵢ[ℝ] E ι) : ℕ → E ι ≃ₗᵢ[ℝ] E ι
| 0 => LinearIsometryEquiv.refl ℝ (E ι)
| k+1 => (Q k).trans (accum Q k)

theorem intertwine (A : E ι →ₗ[ℝ] E ι) (T R : ℕ → E ι →ₗ[ℝ] E ι)
    (Q : ℕ → E ι ≃ₗᵢ[ℝ] E ι) (hT : T 0 = A)
    (hQR : ∀ k x,T k x=Q k (R k x)) (hRQ : ∀ k x,T (k+1) x=R k (Q k x))
    (k : ℕ) (x : E ι) : A (accum Q k x)=accum Q k (T k x) := by
  induction k generalizing x with
  | zero => simp [accum,hT]
  | succ k ih =>
    change A (accum Q k (Q k x))=accum Q k (Q k (T (k+1) x))
    rw [ih,hQR k (Q k x),hRQ]

theorem first_line (A : E ι →ₗ[ℝ] E ι) (T R : ℕ → E ι →ₗ[ℝ] E ι)
    (Q : ℕ → E ι ≃ₗᵢ[ℝ] E ι) (hT : T 0 = A)
    (hQR : ∀ k x,T k x=Q k (R k x)) (hRQ : ∀ k x,T (k+1) x=R k (Q k x))
    (e : E ι) (r : ℕ→ℝ) (hr : ∀ k,R k e=r k • e) (hpos : ∀ k, r k≠0)
    (k : ℕ) : ∃ c : ℝ, c≠0 ∧ vpowers A e k=c • accum Q k e := by
  induction k with
  | zero => exact ⟨1,one_ne_zero,by simp [vpowers,accum]⟩
  | succ k ih =>
    obtain ⟨c,hc,he⟩ := ih
    refine ⟨c*r k,mul_ne_zero hc (hpos k),?_⟩
    rw [vpowers,he,map_smul,intertwine A T R Q hT hQR hRQ k e,hQR,hr,map_smul,map_smul,smul_smul]
    rfl

theorem actual_qr_residual (A : E ι →ₗ[ℝ] E ι) (T R : ℕ → E ι →ₗ[ℝ] E ι)
    (Q : ℕ → E ι ≃ₗᵢ[ℝ] E ι) (hT : T 0 = A)
    (hQR : ∀ k x,T k x=Q k (R k x)) (hRQ : ∀ k x,T (k+1) x=R k (Q k x))
    (e : E ι) (he : ‖e‖=1) (r : ℕ→ℝ) (hr : ∀ k,R k e=r k • e) (hpos : ∀ k,r k≠0)
    (V : E ι ≃ₗ[ℝ] E ι) (lam : ι→ℝ)
    (hdiag : ∀ x i, (V.symm (A x)) i=lam i*(V.symm x) i)
    (hV : ∀ z, ‖V z‖≤2*‖z‖) (hVi : ∀ z, ‖V.symm z‖≤2*‖z‖)
    (i j : ι) (hi : (3/4:ℝ)≤lam i) (hj : lam j≤ -3/4)
    (hoi : (1/2:ℝ)≤|(V.symm e) i|) (hoj : (1/2:ℝ)≤|(V.symm e) j|)
    (m : ℝ) (hm : 0<m) (hmax : ∀ i, |lam i|≤m) (N k : ℕ) (hk : k≤N)
    (hbi : m*(1-1/(8*(N+1:ℝ)))≤|lam i|) (hbj : m*(1-1/(8*(N+1:ℝ)))≤|lam j|)
    (p : ℝ) : (1/64:ℝ)≤‖T k e-p • e‖ := by
  obtain ⟨c,hc,hcEq⟩ := first_line A T R Q hT hQR hRQ e r hr hpos k
  have h := power_residual_bound A V lam e hdiag hV hVi he i j hi hj hoi hoj m hm hmax N k hk hbi hbj p
  rw [hcEq] at h
  have hrew : A (c • accum Q k e)-p • (c • accum Q k e)=c • accum Q k (T k e-p • e) := by
    rw [map_smul,intertwine A T R Q hT hQR hRQ k e,map_sub,map_smul,smul_comm p c,smul_sub]
  rw [hrew,norm_smul,norm_smul,(accum Q k).norm_map,(accum Q k).norm_map,he,mul_one,Real.norm_eq_abs] at h
  apply (le_of_mul_le_mul_left _ (abs_pos.mpr hc))
  linarith

#print axioms actual_qr_residual
end
end QRRebuild
