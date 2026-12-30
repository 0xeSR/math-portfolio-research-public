import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
open scoped RealInnerProductSpace
namespace QRRebuild
noncomputable section
variable {ι : Type*} [Fintype ι]
abbrev E (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

def vpowers (A : E ι →ₗ[ℝ] E ι) (e : E ι) : ℕ → E ι
| 0 => e
| k+1 => A (vpowers A e k)

theorem bernoulli_sub (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - k*x ≤ (1-x)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hm := mul_le_mul_of_nonneg_right ih (show 0≤1-x by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg x)]

theorem balanced_power (m a : ℝ) (hm : 0<m) (ha : 0≤a) (N k : ℕ) (hk : k≤N)
    (h : m*(1-1/(8*(N+1:ℝ)))≤a) : m^k/2≤a^k := by
  let x : ℝ := 1/(8*(N+1:ℝ))
  have hx : 0≤x := by dsimp [x]; positivity
  have hx1 : x≤1 := by
    dsimp [x]; apply (div_le_iff₀ (by positivity)).2; nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  have hhalf : (1/2:ℝ)≤1-(k:ℝ)*x := by
    dsimp [x]; have hk' : (k:ℝ) ≤ N := by exact_mod_cast hk
    have h' : (k:ℝ)/(8*(N+1:ℝ))≤1/2 := by
      apply (div_le_iff₀ (by positivity)).2; nlinarith [Nat.cast_nonneg (α:=ℝ) N]
    rw [mul_one_div]; linarith
  have hb := hhalf.trans (bernoulli_sub x hx hx1 k)
  calc
    m^k/2 = m^k*(1/2) := by ring
    _ ≤ m^k*(1-x)^k := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (m*(1-x))^k := (mul_pow ..).symm
    _ ≤ a^k := pow_le_pow_left₀ (mul_nonneg hm.le (by linarith)) h k

theorem power_coords (A : E ι →ₗ[ℝ] E ι) (V : E ι ≃ₗ[ℝ] E ι)
    (lam : ι→ℝ) (e : E ι) (hdiag : ∀ x i, (V.symm (A x)) i=lam i*(V.symm x) i)
    (k : ℕ) (i : ι) : (V.symm (vpowers A e k)) i=(lam i)^k*(V.symm e) i := by
  induction k with
  | zero => simp [vpowers]
  | succ k ih => rw [vpowers,hdiag,ih,pow_succ]; ring

theorem power_norm_bound (A : E ι →ₗ[ℝ] E ι) (V : E ι ≃ₗ[ℝ] E ι)
    (lam : ι→ℝ) (e : E ι) (hdiag : ∀ x i, (V.symm (A x)) i=lam i*(V.symm x) i)
    (hV : ∀ z, ‖V z‖≤2*‖z‖) (hVi : ∀ z, ‖V.symm z‖≤2*‖z‖)
    (he : ‖e‖=1) (m : ℝ) (hm : 0<m) (hmax : ∀ i, |lam i|≤m) (k : ℕ) :
    ‖vpowers A e k‖≤4*m^k := by
  let y := vpowers A e k
  have hcoord (i:ι) : |(V.symm y) i|≤m^k*|(V.symm e) i| := by
    rw [power_coords A V lam e hdiag k i,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hmax i) k) (abs_nonneg _)
  have hn : ‖V.symm y‖≤m^k*‖V.symm e‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hcoord i)
    rw [sq_abs,mul_pow,sq_abs] at h
    exact h
  have h2 := hVi e
  rw [he,mul_one] at h2
  calc
    ‖y‖ = ‖V (V.symm y)‖ := by simp
    _ ≤ 2*‖V.symm y‖ := hV _
    _ ≤ 2*(m^k*‖V.symm e‖) := mul_le_mul_of_nonneg_left hn (by norm_num)
    _ ≤ 2*(m^k*2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)
    _ = _ := by ring

theorem power_residual_bound (A : E ι →ₗ[ℝ] E ι) (V : E ι ≃ₗ[ℝ] E ι)
    (lam : ι→ℝ) (e : E ι) (hdiag : ∀ x i, (V.symm (A x)) i=lam i*(V.symm x) i)
    (hV : ∀ z, ‖V z‖≤2*‖z‖) (hVi : ∀ z, ‖V.symm z‖≤2*‖z‖)
    (he : ‖e‖=1) (i j : ι) (hi : (3/4:ℝ)≤lam i) (hj : lam j≤ -3/4)
    (hoi : (1/2:ℝ)≤|(V.symm e) i|) (hoj : (1/2:ℝ)≤|(V.symm e) j|)
    (m : ℝ) (hm : 0<m) (hmax : ∀ i, |lam i|≤m) (N k : ℕ) (hk : k≤N)
    (hbi : m*(1-1/(8*(N+1:ℝ)))≤|lam i|) (hbj : m*(1-1/(8*(N+1:ℝ)))≤|lam j|)
    (p : ℝ) : (1/64:ℝ)*‖vpowers A e k‖ ≤ ‖A (vpowers A e k)-p • vpowers A e k‖ := by
  let y := vpowers A e k
  have hpow (l : ι) (ho:(1/2:ℝ)≤|(V.symm e) l|)
      (hb:m*(1-1/(8*(N+1:ℝ)))≤|lam l|) : m^k/4 ≤ |(V.symm y) l| := by
    rw [power_coords A V lam e hdiag k l,abs_mul,abs_pow]
    have h := balanced_power m |lam l| hm (abs_nonneg _) N k hk hb
    calc
      m^k/4 = (m^k/2)*(1/2) := by ring
      _ ≤ _ := mul_le_mul h ho (by norm_num) (by positivity)
  have hsep : (1/2:ℝ)≤|lam i-p| ∨ (1/2:ℝ)≤|lam j-p| := by
    by_contra! h
    have h1 := (abs_lt.mp h.1).2
    have h2 := (abs_lt.mp h.2).1
    linarith
  obtain ⟨l,hl,hls⟩ : ∃ l : ι, m^k/4≤|(V.symm y) l| ∧ (1/2:ℝ)≤|lam l-p| := by
    rcases hsep with h|h
    · exact ⟨i,hpow i hoi hbi,h⟩
    · exact ⟨j,hpow j hoj hbj,h⟩
  have hx : (V.symm (A y - p • y)) l=(lam l-p)*(V.symm y) l := by
    rw [map_sub,map_smul]; simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]; rw [hdiag]; ring
  have hmcoord : m^k/8 ≤ |(V.symm (A y-p • y)) l| := by
    rw [hx,abs_mul]
    calc
      m^k/8=(1/2)*(m^k/4) := by ring
      _ ≤ _ := mul_le_mul hls hl (by positivity) (abs_nonneg _)
  have hnormcoord : |(V.symm (A y-p • y)) l|≤‖V.symm (A y-p • y)‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (V.symm (A y-p • y)) l
  have hh := hmcoord.trans (hnormcoord.trans (hVi _))
  have hy := power_norm_bound A V lam e hdiag hV hVi he m hm hmax k
  change (1/64:ℝ)*‖y‖≤‖A y-p • y‖
  linarith

#print axioms power_coords
#print axioms power_norm_bound
#print axioms power_residual_bound
end
end QRRebuild
