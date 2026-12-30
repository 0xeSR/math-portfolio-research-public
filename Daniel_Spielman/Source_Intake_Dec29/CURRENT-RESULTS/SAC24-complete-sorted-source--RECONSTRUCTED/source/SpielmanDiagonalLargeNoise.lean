import SpielmanDiagonalGapFinal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
open Matrix MeasureTheory ProbabilityTheory Finset Set Filter
open scoped NNReal ENNReal Topology
namespace DiagonalGap
open SmoothedGaussian

lemma gaussian_scaled_interval (σ : ℝ) (hσ : 0<σ) (a b : ℝ) :
    gaussianReal 0 (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0) (Icc (σ*a) (σ*b)) =
      gaussianReal 0 1 (Icc a b) := by
  have h := gaussianReal_map_const_mul (μ:=0) (v:=1) σ
  simp only [mul_zero,mul_one] at h
  rw [← h,Measure.map_apply (by fun_prop) measurableSet_Icc]
  congr 1
  ext t
  simp only [Set.mem_preimage,Set.mem_Icc,mul_le_mul_iff_right₀ hσ]

lemma positive_gaussian_interval (a b : ℝ) (hab : a<b) :
    0<gaussianReal 0 1 (Icc a b) := by
  by_contra! h
  have hz : gaussianReal 0 1 (Icc a b)=0 := le_antisymm h bot_le
  have hv := gaussianReal_absolutelyContinuous' 0 (v:=1) one_ne_zero hz
  rw [Real.volume_Icc,ENNReal.ofReal_eq_zero] at hv
  linarith

def box (σ : ℝ) : Set (W 2) :=
  {d | d 0 ∈ Icc σ (σ*(11/10)) ∧ d 1 ∈ Icc (σ*(12/10)) (σ*(13/10))}

noncomputable def positiveMass : ℝ≥0∞ :=
  gaussianReal 0 1 (Icc 1 (11/10)) * gaussianReal 0 1 (Icc (12/10) (13/10))

lemma box_mass (σ : ℝ) (hσ : 0<σ) :
    isotropic (ι:=Fin 2) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0) (box σ)=positiveMass := by
  have hm : MeasurableSet (box σ) := measurableSet_Icc.preimage (by fun_prop) |>.inter
    (measurableSet_Icc.preimage (by fun_prop))
  unfold isotropic
  rw [Measure.map_apply (f := WithLp.toLp 2) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable hm]
  let s : Fin 2 → Set ℝ := fun i => if i=0 then Icc σ (σ*(11/10)) else Icc (σ*(12/10)) (σ*(13/10))
  have he : (WithLp.toLp 2) ⁻¹' box σ = Set.univ.pi s := by
    ext d
    change (d 0 ∈ Icc σ (σ*(11/10)) ∧ d 1 ∈ Icc (σ*(12/10)) (σ*(13/10))) ↔ _
    rw [Set.mem_univ_pi]
    constructor
    · rintro ⟨h0,h1⟩ i
      fin_cases i <;> simp_all [s]
    · intro h
      exact ⟨by simpa [s] using h 0,by simpa [s] using h 1⟩
  rw [he,Measure.pi_pi,Fin.prod_univ_two]
  change gaussianReal 0 _ (Icc σ (σ*(11/10))) * gaussianReal 0 _ (Icc (σ*(12/10)) (σ*(13/10))) = positiveMass
  rw [show Icc σ (σ*(11/10)) = Icc (σ*1) (σ*(11/10)) by simp, gaussian_scaled_interval σ hσ,gaussian_scaled_interval σ hσ]
  rfl

lemma positiveMass_real : 0<positiveMass.toReal := by
  apply ENNReal.toReal_pos
  · exact (ENNReal.mul_pos (positive_gaussian_interval 1 (11/10) (by norm_num)).ne'
      (positive_gaussian_interval (12/10) (13/10) (by norm_num)).ne').ne'
  · unfold positiveMass
    finiteness

lemma diagonal_coord_eigen (d : W 2) (i : Fin 2) :
    applyMat (perturb (0 : Matrix (Fin 2) (Fin 2) ℝ) d) (basisVec i) = d i•basisVec i := by
  ext j
  change (Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℝ) (perturb 0 d) (basisVec i)).ofLp j = _
  rw [Matrix.ofLp_toEuclideanCLM]
  simp [perturb,Matrix.mulVec_diagonal,basisVec]
  split <;> simp_all

lemma diagonal_eigen_index (d : W 2) (i : Fin 2) :
    ∃ j : Fin 2, (perturb_hermitian 0 Matrix.isHermitian_zero d).eigenvalues j=d i := by
  have hb : basisVec i≠0 := by intro h; have := basis_norm i; simp [h] at this
  have hr : ‖applyMat (perturb 0 d) (basisVec i)-d i•basisVec i‖≤0*‖basisVec i‖ := by
    rw [diagonal_coord_eigen,sub_self,norm_zero,zero_mul]
  obtain ⟨j,hj⟩ := approximate_eigen_near (perturb_hermitian 0 Matrix.isHermitian_zero d) (basisVec i) hb _ 0 le_rfl hr
  exact ⟨j,sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hj (abs_nonneg _)))⟩

/-- In dimension two the sorted-by-absolute-value adjacent gap is exactly
the gap between the two indices, with the smaller absolute value in the denominator. -/
def orderedTwoGap : Set (W 2) :=
  {d | ∃ a b : Fin 2, a≠b ∧
    |(perturb_hermitian 0 Matrix.isHermitian_zero d).eigenvalues a| ≤
      |(perturb_hermitian 0 Matrix.isHermitian_zero d).eigenvalues b| ∧
    0 < (perturb_hermitian 0 Matrix.isHermitian_zero d).eigenvalues a ∧
    |(perturb_hermitian 0 Matrix.isHermitian_zero d).eigenvalues b -
      (perturb_hermitian 0 Matrix.isHermitian_zero d).eigenvalues a| ≤
      |(perturb_hermitian 0 Matrix.isHermitian_zero d).eigenvalues a|/2}

lemma box_subset_ordered (σ : ℝ) (hσ : 0<σ) : box σ ⊆ orderedTwoGap := by
  intro d hd
  obtain ⟨⟨h0,h0'⟩,⟨h1,h1'⟩⟩ := hd
  obtain ⟨a,ha⟩ := diagonal_eigen_index d 0
  obtain ⟨b,hb⟩ := diagonal_eigen_index d 1
  have hlt : d 0<d 1 := by linarith
  have hp0 : 0<d 0 := hσ.trans_le h0
  have hp1 : 0<d 1 := hp0.trans hlt
  refine ⟨a,b,?_,?_,?_,?_⟩
  · intro h; rw [h,hb] at ha; linarith
  · rw [ha,hb,abs_of_pos hp0,abs_of_pos hp1]; exact hlt.le
  · rwa [ha]
  · rw [ha,hb,abs_of_pos hp0,abs_of_pos (sub_pos.mpr hlt)]
    linarith

theorem literal_no_polynomial_all_sigma :
    ¬ ∃ C k : ℝ, 0<C ∧ 0<k ∧ ∀ σ : ℝ, 0<σ →
      (isotropic (ι:=Fin 2) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0)).real orderedTwoGap ≤ C*σ^(-k) := by
  rintro ⟨C,k,hC,hk,h⟩
  have hlim : Tendsto (fun σ : ℝ => C*σ^(-k)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C)).mul (tendsto_rpow_neg_atTop hk)
  have hEvent : ∀ᶠ σ : ℝ in atTop, C*σ^(-k)<positiveMass.toReal :=
    hlim.eventually (Iio_mem_nhds positiveMass_real)
  have hPos : ∀ᶠ σ : ℝ in atTop, 0<σ := eventually_gt_atTop 0
  obtain ⟨σ,hσ,hσlt⟩ := (hPos.and hEvent).exists
  have hlow : positiveMass.toReal ≤ (isotropic (ι:=Fin 2) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0)).real orderedTwoGap := by
    have hh := measureReal_mono (μ:=isotropic (ι:=Fin 2) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0)) (box_subset_ordered σ hσ)
    simpa only [Measure.real,box_mass σ hσ] using hh
  exact (not_lt_of_ge (hlow.trans (h σ hσ))) hσlt

#print axioms literal_no_polynomial_all_sigma
end DiagonalGap
