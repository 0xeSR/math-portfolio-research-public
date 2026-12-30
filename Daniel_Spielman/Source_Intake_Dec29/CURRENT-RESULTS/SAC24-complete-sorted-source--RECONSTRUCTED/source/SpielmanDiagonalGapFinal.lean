import SpielmanDiagonalGapProbability
import SpielmanDiagonalBadMeasurable
import Mathlib.Tactic
open Matrix MeasureTheory ProbabilityTheory Finset Set
open scoped InnerProductSpace NNReal ENNReal
namespace DiagonalGap
open SmoothedGaussian

def relativeGap {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hM : M.IsHermitian) (x : ℝ) : Set (W (n+1)) :=
  {d | ∃ a b : Fin (n+1), a≠b ∧
    |(perturb_hermitian M hM d).eigenvalues b -
      (perturb_hermitian M hM d).eigenvalues a| ≤
        |(perturb_hermitian M hM d).eigenvalues a|/x}

lemma frobenius_entry_le_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : (∑ i, ∑ j, (M i j)^2)≤1) (i j : Fin n) : |M i j|≤1 := by
  have h1 : (M i j)^2 ≤ ∑ k, (M i k)^2 :=
    single_le_sum (fun k _ => sq_nonneg _) (mem_univ j)
  have h2 : (∑ k, (M i k)^2) ≤ ∑ l, ∑ k, (M l k)^2 :=
    single_le_sum (fun l _ => sum_nonneg (fun k _ => sq_nonneg _)) (mem_univ i)
  have h3 := h1.trans (h2.trans hM)
  rw [← sq_abs] at h3
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using h3)

lemma relative_subset {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hM : M.IsHermitian) (hF : (∑ i, ∑ j, (M i j)^2)≤1)
    (x : ℝ) (hx : 1<x) :
    relativeGap M hM x ⊆ absoluteGap M hM (2*(n+1:ℝ)^2/Real.sqrt x) ∪
      {d | ∃ i : Fin (n+1), Real.sqrt x ≤ |d i|} := by
  intro d hd
  by_cases hh : ∃ i : Fin (n+1), Real.sqrt x ≤ |d i|
  · exact Or.inr hh
  left
  obtain ⟨a,b,hab,hgap⟩ := hd
  have hR : 0<Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have hR1 : 1≤Real.sqrt x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx.le
  have hRs : (Real.sqrt x)^2=x := Real.sq_sqrt (by linarith)
  let hA := perturb_hermitian M hM d
  have hentry : ∀ i j, |perturb M d i j|≤2*Real.sqrt x := by
    intro i j
    have hm := frobenius_entry_le_one M hF i j
    unfold perturb
    change |M i j + Matrix.diagonal (fun k => d k) i j|≤_
    by_cases hij : i=j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      have hdi := lt_of_not_ge (fun h => hh ⟨i,h⟩)
      exact (abs_add_le _ _).trans (by linarith)
    · rw [Matrix.diagonal_apply_ne _ hij,add_zero]
      linarith
  have hev := eigenvalue_entry_bound (Nat.succ_pos n) (perturb M d)
    (2*Real.sqrt x) (by positivity) hentry (hA.eigenvectorBasis a)
    (hA.eigenvectorBasis.orthonormal.1 a) (hA.eigenvalues a) (eigen_apply hA a)
  refine ⟨a,b,hab,hgap.trans ?_⟩
  have hb : |hA.eigenvalues a|≤2*(n+1:ℝ)^2*Real.sqrt x := by
    push_cast at hev
    convert hev using 1 <;> ring
  change |hA.eigenvalues a|/x ≤ _
  calc
    _ ≤ (2*(n+1:ℝ)^2*Real.sqrt x)/x := div_le_div_of_nonneg_right hb (by linarith)
    _ = 2*(n+1:ℝ)^2/Real.sqrt x := by
      field_simp
      nlinarith only [hRs]

lemma gaussian_density_sigma (σ : ℝ) (hσ : 0<σ) :
    (Real.sqrt (2*Real.pi*(σ^2)))⁻¹ ≤ σ⁻¹ := by
  have h : σ≤Real.sqrt (2*Real.pi*σ^2) := by
    rw [← Real.sqrt_sq hσ.le]
    apply Real.sqrt_le_sqrt
    rw [Real.sq_sqrt (sq_nonneg σ)]
    nlinarith [mul_nonneg (show 0≤2*Real.pi-1 by linarith [Real.two_le_pi]) (sq_nonneg σ)]
  exact inv_anti₀ hσ h

/-- Polynomial tail for the minimum relative symmetric eigenvalue gap under actual
iid diagonal Gaussian noise, in the small-noise regime (0 < σ ≤ 1).
The event is stronger than the original consecutive-eigenvalues event:
all distinct spectral indices, including repeated eigenvalues, are considered. -/
theorem conjecture23_small_noise (n : ℕ) (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hM : M.IsHermitian) (hF : (∑ i, ∑ j, (M i j)^2)≤1)
    (σ : ℝ) (hσ : 0<σ) (hσ1 : σ≤1) (x : ℝ) (hx : 1<x) :
    (isotropic (ι:=Fin (n+1)) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0)).real
      (relativeGap M hM x) ≤ 9*(n+1:ℝ)^6/(σ*Real.sqrt x) := by
  let v : ℝ≥0 := ⟨σ^2,sq_nonneg σ⟩
  let μ : Measure (W (n+1)) := isotropic v
  let R := Real.sqrt x
  let eps := 2*(n+1:ℝ)^2/R
  have hR : 0<R := Real.sqrt_pos.2 (by linarith)
  have hR1 : 1≤R := by
    dsimp [R]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx.le
  have hv : v≠0 := by intro hh; have h := congrArg (fun a : ℝ≥0 => (a:ℝ)) hh; change σ^2=0 at h; nlinarith
  have hv1 : (v:ℝ)≤1 := by change σ^2≤1; nlinarith
  have hn : (1:ℝ)≤n+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hMeas : ∀ i, MeasurableSet (witnessedCoord M i eps) := fun i => measurableSet_badCoord M i eps
  have hAbs := absolute_gap_probability M hM eps (by positivity) v hv hMeas
  have hTail := max_coord_tail (n:=n+1) v R hR
  have hden : (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ ≤ σ⁻¹ := gaussian_density_sigma σ hσ
  have hAbs' : μ.real (absoluteGap M hM eps) ≤ 8*(n+1:ℝ)^6/(σ*R) := by
    apply hAbs.trans
    calc
      _ ≤ (n+1:ℝ)*(n+1:ℝ)*σ⁻¹*(4*eps*(n+1:ℝ)^2) := by
        gcongr
        exact le_add_of_nonneg_right zero_le_one
      _ = _ := by dsimp only [eps]; field_simp; ring
  have hTail' : μ.real {d | ∃ i : Fin (n+1), R ≤ |d i|} ≤ (n+1:ℝ)^6/(σ*R) := by
    apply hTail.trans
    push_cast
    calc
      _ ≤ (n+1:ℝ)*1/R^2 := by gcongr
      _ ≤ (n+1:ℝ)^6/R^2 := div_le_div_of_nonneg_right (by rw [mul_one]; exact le_self_pow₀ hn (by norm_num)) (by positivity)
      _ ≤ (n+1:ℝ)^6/(σ*R) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        calc
          σ*R ≤ 1*R := mul_le_mul_of_nonneg_right hσ1 hR.le
          _ ≤ R^2 := by nlinarith
  change μ.real (relativeGap M hM x) ≤ _
  calc
    _ ≤ μ.real (absoluteGap M hM eps ∪ {d | ∃ i : Fin (n+1),R≤|d i|}) :=
      measureReal_mono (relative_subset M hM hF x hx)
    _ ≤ μ.real (absoluteGap M hM eps) + μ.real {d | ∃ i : Fin (n+1),R≤|d i|} :=
      measureReal_union_le _ _
    _ ≤ 8*(n+1:ℝ)^6/(σ*R)+(n+1:ℝ)^6/(σ*R) := add_le_add hAbs' hTail'
    _ = _ := by dsimp only [R]; ring

#print axioms conjecture23_small_noise
end DiagonalGap
