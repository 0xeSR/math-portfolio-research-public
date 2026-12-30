import SpielmanDiagonalLargeNoise
import SpielmanGaussianMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic
open Matrix MeasureTheory ProbabilityTheory Finset Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
namespace C24Recovered
open SmoothedGaussian DiagonalGap
abbrev FlatRect (m n : ℕ) := EuclideanSpace ℝ (Fin m × Fin n)

def perturbRect {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (g : FlatRect m n) :
    Matrix (Fin m) (Fin n) ℝ := fun i j => A i j + g (i,j)

def gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ := A*Aᴴ

lemma gram_psd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : (gram A).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose A

noncomputable def singular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  Real.sqrt ((gram_psd A).isHermitian.eigenvalues i)

lemma singular_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : 0≤singular A i := Real.sqrt_nonneg _

lemma singular_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    singular A i ^ 2 = (gram_psd A).isHermitian.eigenvalues i := by
  unfold singular
  exact Real.sq_sqrt ((gram_psd A).eigenvalues_nonneg i)

def relativeSingularGap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : ℝ) : Set (FlatRect m n) :=
  {g | ∃ a b : Fin m, a≠b ∧ 0<singular (perturbRect A g) a ∧
    singular (perturbRect A g) a ≤ singular (perturbRect A g) b ∧
    singular (perturbRect A g) b-singular (perturbRect A g) a ≤ singular (perturbRect A g) a/x}

-- Actual Gaussian signless 2x2 box near sigma times identity.
noncomputable def lo (ij : Fin 2 × Fin 2) : ℝ := if ij.1=ij.2 then 1-1/100 else -(1/100)
noncomputable def hi (ij : Fin 2 × Fin 2) : ℝ := if ij.1=ij.2 then 1+1/100 else 1/100

def matrixBox (σ : ℝ) : Set (FlatRect 2 2) := {g | ∀ ij, g ij ∈ Icc (σ*lo ij) (σ*hi ij)}
noncomputable def boxMass : ℝ≥0∞ := ∏ ij : Fin 2 × Fin 2, gaussianReal 0 1 (Icc (lo ij) (hi ij))

lemma box_mass (σ : ℝ) (hσ : 0<σ) :
    (isotropic (ι:=Fin 2 × Fin 2) (⟨σ^2,sq_nonneg σ⟩:ℝ≥0)) (matrixBox σ)=boxMass := by
  have hm : MeasurableSet (matrixBox σ) := by
    have he : matrixBox σ=⋂ ij : Fin 2 × Fin 2, (fun g:FlatRect 2 2=>g ij) ⁻¹' Icc (σ*lo ij) (σ*hi ij) := by ext g;simp [matrixBox]
    rw [he]
    exact MeasurableSet.iInter (fun ij=>measurableSet_Icc.preimage (by fun_prop))
  unfold isotropic
  rw [Measure.map_apply (f:=WithLp.toLp 2) (MeasurableEquiv.toLp 2 (Fin 2 × Fin 2 → ℝ)).measurable hm]
  let s : Fin 2 × Fin 2 → Set ℝ := fun ij=>Icc (σ*lo ij) (σ*hi ij)
  have he : (WithLp.toLp 2) ⁻¹' matrixBox σ=Set.univ.pi s := by
    ext d
    change (∀ ij, d ij ∈ Icc (σ*lo ij) (σ*hi ij)) ↔ d ∈ Set.univ.pi s
    rw [Set.mem_univ_pi]
  rw [he,Measure.pi_pi]
  unfold boxMass
  apply prod_congr rfl
  intro ij _
  exact gaussian_scaled_interval σ hσ (lo ij) (hi ij)

lemma box_mass_pos : 0<boxMass.toReal := by
  apply ENNReal.toReal_pos
  · unfold boxMass
    apply prod_ne_zero_iff.mpr
    intro ij _
    exact (positive_gaussian_interval (lo ij) (hi ij) (by unfold lo hi;split <;> simp_all <;> norm_num)).ne'
  · unfold boxMass
    exact ENNReal.prod_ne_top (fun ij _=>measure_ne_top _ _)

lemma box_entry_error (σ : ℝ) (hσ : 0<σ) (g : FlatRect 2 2) (hg : g ∈ matrixBox σ) (i j : Fin 2) :
    |g (i,j) - if i=j then σ else 0| ≤ σ/100 := by
  have h := hg (i,j)
  unfold lo hi at h
  simp only [Prod.fst,Prod.snd,Set.mem_Icc] at h
  by_cases hij:i=j <;> simp [hij] at h ⊢ <;> exact abs_le.mpr (by constructor <;> nlinarith [h.1,h.2])

-- Direct coordinate products give a close Gram matrix; no numerical singular computation.
lemma gram_box_error (σ : ℝ) (hσ : 0<σ) (g : FlatRect 2 2) (hg : g ∈ matrixBox σ) (i j : Fin 2) :
    |(gram (perturbRect 0 g) - σ^2 • (1:Matrix (Fin 2) (Fin 2) ℝ)) i j| ≤ σ^2/40 := by
  have h00 := box_entry_error σ hσ g hg 0 0
  have h01 := box_entry_error σ hσ g hg 0 1
  have h10 := box_entry_error σ hσ g hg 1 0
  have h11 := box_entry_error σ hσ g hg 1 1
  norm_num at h00 h01 h10 h11
  let e : Fin 2 → Fin 2 → ℝ := fun k l=>g (k,l)-if k=l then σ else 0
  have he k l : |e k l|≤σ/100 := box_entry_error σ hσ g hg k l
  have hprod k l u v : |e k l * e u v|≤σ^2/10000 := by
    rw [abs_mul]
    have h := mul_le_mul (he k l) (he u v) (abs_nonneg _) (by positivity : 0≤σ/100)
    nlinarith
  have hlin k l : |σ*e k l|≤σ^2/100 := by
    rw [abs_mul,abs_of_pos hσ]
    nlinarith [mul_le_mul_of_nonneg_left (he k l) hσ.le]
  have hG : (gram (perturbRect 0 g) - σ^2 • (1:Matrix (Fin 2) (Fin 2) ℝ)) i j =
      σ*e j i + σ*e i j + ∑ k : Fin 2, e i k * e j k := by
    fin_cases i <;> fin_cases j <;> simp [gram,perturbRect,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,e] <;> ring
  rw [hG]
  calc
    _ ≤ |σ*e j i+σ*e i j| + |∑ k : Fin 2,e i k*e j k| := abs_add_le _ _
    _ ≤ (|σ*e j i|+|σ*e i j|)+∑ k : Fin 2,|e i k*e j k| := add_le_add (abs_add_le _ _) (abs_sum_le_sum_abs _ _)
    _ ≤ (σ^2/100+σ^2/100)+∑ _k : Fin 2,σ^2/10000 := add_le_add (add_le_add (hlin _ _) (hlin _ _)) (sum_le_sum (fun k _ => hprod _ _ _ _))
    _ ≤ _ := by simp; nlinarith [sq_nonneg σ]

lemma eigen_sub_scalar_action (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian) (s : ℝ) (i : Fin 2) :
    applyMat (A-s•(1:Matrix (Fin 2) (Fin 2) ℝ)) (hA.eigenvectorBasis i)=
      (hA.eigenvalues i-s) • (hA.eigenvectorBasis i) := by
  ext j
  change (Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℝ) (A-s•(1:Matrix (Fin 2) (Fin 2) ℝ)) (hA.eigenvectorBasis i)).ofLp j = _
  rw [Matrix.ofLp_toEuclideanCLM]
  change ((A-s•(1:Matrix (Fin 2) (Fin 2) ℝ)).mulVec (hA.eigenvectorBasis i).ofLp) j = _
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  have h := congrFun (hA.mulVec_eigenvectorBasis i) j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at *
  change (A.mulVec (hA.eigenvectorBasis i).ofLp) j - s*(hA.eigenvectorBasis i) j = (hA.eigenvalues i-s)*(hA.eigenvectorBasis i) j
  rw [h]
  ring

lemma singular_box_bound (σ : ℝ) (hσ : 0<σ) (g : FlatRect 2 2) (hg : g ∈ matrixBox σ) (i : Fin 2) :
    9*σ/10 ≤ singular (perturbRect 0 g) i ∧ singular (perturbRect 0 g) i ≤ 11*σ/10 := by
  let A := gram (perturbRect 0 g)
  let hA := (gram_psd (perturbRect 0 g)).isHermitian
  have h := eigenvalue_entry_bound (by decide : 0<2) (A-σ^2•(1:Matrix (Fin 2) (Fin 2) ℝ)) (σ^2/40) (by positivity)
      (gram_box_error σ hσ g hg) (hA.eigenvectorBasis i) (hA.eigenvectorBasis.orthonormal.1 i)
      (hA.eigenvalues i-σ^2) (eigen_sub_scalar_action A hA (σ^2) i)
  norm_num at h
  have hsq := singular_sq (perturbRect 0 g) i
  have hnn := singular_nonneg (perturbRect 0 g) i
  have hl := (abs_le.mp h).1
  have hh := (abs_le.mp h).2
  change -(4*(σ^2/40))≤ hA.eigenvalues i-σ^2 at hl
  change hA.eigenvalues i-σ^2≤4*(σ^2/40) at hh
  change singular (perturbRect 0 g) i ^2=hA.eigenvalues i at hsq
  constructor
  · by_contra! hn
    have hp := (sq_lt_sq₀ hnn (by positivity : 0≤9*σ/10)).2 hn
    nlinarith
  · by_contra! hn
    have hp := (sq_lt_sq₀ (by positivity : 0≤11*σ/10) hnn).2 hn
    nlinarith

lemma box_subset_gap (σ : ℝ) (hσ : 0<σ) :
    matrixBox σ ⊆ relativeSingularGap (0:Matrix (Fin 2) (Fin 2) ℝ) 2 := by
  intro g hg
  have h0 := singular_box_bound σ hσ g hg 0
  have h1 := singular_box_bound σ hσ g hg 1
  by_cases h : singular (perturbRect 0 g) 0 ≤ singular (perturbRect 0 g) 1
  · exact ⟨0,1,by decide,by linarith [h0.1],h,by linarith [h0.1,h1.2]⟩
  · exact ⟨1,0,by decide,by linarith [h1.1],by linarith,by linarith [h1.1,h0.2]⟩

theorem literal_unrestricted_noise_disproof :
    ¬ ∃ C k : ℝ, 0<C ∧ 0<k ∧ ∀ σ : ℝ, 0<σ →
      (isotropic (ι:=Fin 2 × Fin 2) (⟨σ^2,sq_nonneg σ⟩:ℝ≥0)).real
        (relativeSingularGap (0:Matrix (Fin 2) (Fin 2) ℝ) 2) ≤ C*σ^(-k) := by
  rintro ⟨C,k,hC,hk,h⟩
  have hlim : Tendsto (fun σ:ℝ=>C*σ^(-k)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C)).mul (tendsto_rpow_neg_atTop hk)
  have hEvent : ∀ᶠ σ:ℝ in atTop,C*σ^(-k)<boxMass.toReal := hlim.eventually (Iio_mem_nhds box_mass_pos)
  obtain ⟨σ,hσ,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and hEvent).exists
  have hl : boxMass.toReal ≤ (isotropic (ι:=Fin 2 × Fin 2) (⟨σ^2,sq_nonneg σ⟩:ℝ≥0)).real
       (relativeSingularGap (0:Matrix (Fin 2) (Fin 2) ℝ) 2) := by
    have hm := measureReal_mono (μ:=isotropic (ι:=Fin 2 × Fin 2) (⟨σ^2,sq_nonneg σ⟩:ℝ≥0)) (box_subset_gap σ hσ)
    simpa only [Measure.real,box_mass σ hσ] using hm
  exact (not_lt_of_ge (hl.trans (h σ hσ))) hh

#print axioms singular_sq
#print axioms box_subset_gap
#print axioms literal_unrestricted_noise_disproof
end C24Recovered
