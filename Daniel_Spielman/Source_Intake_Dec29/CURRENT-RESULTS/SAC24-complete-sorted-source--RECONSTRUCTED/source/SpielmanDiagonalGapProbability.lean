import SpielmanDiagonalPerturb
import SpielmanDiagonalTail
import Mathlib.Tactic
open Matrix MeasureTheory ProbabilityTheory Finset Set
open scoped InnerProductSpace NNReal ENNReal
namespace DiagonalGap
open SmoothedGaussian

def witnessedCoord {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i : Fin (n+1)) (eps : ℝ) : Set (W (n+1)) :=
  {d | ∃ (l nu : ℝ) (u : W (n+1)) (w : W n),
    ‖u‖=1 ∧ ‖w‖=1 ∧ 1/(n+1:ℝ) ≤ |u i| ∧ |l-nu|≤eps ∧
    applyMat (perturb M d) u=l•u ∧ applyMat (minor (perturb M d) i) w=nu•w}

lemma fiber_subset {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hM : M.IsHermitian)
    (i : Fin (n+1)) (eps : ℝ) (d : W (n+1)) :
    {t | d + t•basisVec i ∈ witnessedCoord M i eps} ⊆
      ⋃ j : Fin n, scalarWitness M d i
        ((perturb_hermitian M hM d).submatrix i.succAbove |>.eigenvalues j) eps := by
  intro t ht
  obtain ⟨l,nu,u,w,hu,hw,hui,hgap,hEu,hEw⟩ := ht
  rw [minor_coord_const] at hEw
  let hB := (perturb_hermitian M hM d).submatrix i.succAbove
  have hw0 : w≠0 := by intro hh; simp [hh] at hw
  have hr : ‖applyMat (minor (perturb M d) i) w - nu•w‖ ≤ 0*‖w‖ := by rw [hEw,sub_self,norm_zero,zero_mul]
  obtain ⟨j,hj⟩ := approximate_eigen_near hB w hw0 nu 0 le_rfl hr
  have hnu : hB.eigenvalues j=nu := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hj (abs_nonneg _)))
  refine mem_iUnion.mpr ⟨j, l,u,hu,hui,?_ ,hEu⟩
  change |l-hB.eigenvalues j|≤eps
  rwa [hnu]

lemma coordinate_probability_bound {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hM : M.IsHermitian) (i : Fin (n+1)) (eps : ℝ) (heps : 0≤eps)
    (v : ℝ≥0) (hv : v≠0) (hMeas : MeasurableSet (witnessedCoord M i eps)) :
    (isotropic (ι:=Fin (n+1)) v) (witnessedCoord M i eps) ≤
      (n:ℝ≥0∞) * (ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹) *
        ENNReal.ofReal (2*(2*eps*(n+1:ℝ)^2))) := by
  apply coordinate_fiber_bound v (basisVec i) (basis_norm i) _ hMeas
  intro d
  apply (measure_mono (fiber_subset M hM i eps d)).trans
  calc
    _ ≤ ∑ j : Fin n, gaussianReal 0 v
        (scalarWitness M d i ((perturb_hermitian M hM d).submatrix i.succAbove |>.eigenvalues j) eps) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin n, ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹) *
        ENNReal.ofReal (2*(2*eps*(n+1:ℝ)^2)) := by
      apply sum_le_sum
      intro j _
      apply scalar_diameter_measure 0 hv _ (by positivity)
      exact scalar_witness_diameter M hM d i _ eps heps
    _ = _ := by simp [nsmul_eq_mul]

def absoluteGap {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hM : M.IsHermitian) (eps : ℝ) : Set (W (n+1)) :=
  {d | ∃ a b : Fin (n+1), a≠b ∧
    |(perturb_hermitian M hM d).eigenvalues b -
      (perturb_hermitian M hM d).eigenvalues a|≤eps}

lemma gap_subset_coord {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hM : M.IsHermitian) (eps : ℝ) (heps : 0≤eps) :
    absoluteGap M hM eps ⊆ ⋃ i : Fin (n+1), witnessedCoord M i eps := by
  intro d hd
  obtain ⟨a,b,hab,hgap⟩ := hd
  let hA := perturb_hermitian M hM d
  let u := hA.eigenvectorBasis a
  let v := hA.eigenvectorBasis b
  have hu : ‖u‖=1 := hA.eigenvectorBasis.orthonormal.1 a
  have hv : ‖v‖=1 := hA.eigenvectorBasis.orthonormal.1 b
  have huv : ⟪u,v⟫_ℝ=0 := hA.eigenvectorBasis.orthonormal.2 hab
  obtain ⟨i,hui⟩ := exists_large_coordinate (Nat.succ_pos n) u hu
  have hui' : 1/(n+1:ℝ)≤|u i| := by push_cast at hui; exact hui
  have hu0 : u i≠0 := by intro hz; rw [hz,abs_zero] at hui'; exact (not_le_of_gt (by positivity : 0<1/(n+1:ℝ))) hui'
  obtain ⟨j,hj⟩ := nearby_minor_eigenvalue hA i u v hu hv huv hu0 _ _ eps heps hgap
    (eigen_apply hA a) (eigen_apply hA b)
  let hB := hA.submatrix i.succAbove
  refine mem_iUnion.mpr ⟨i, hA.eigenvalues a, hB.eigenvalues j, u, hB.eigenvectorBasis j,
    hu, hB.eigenvectorBasis.orthonormal.1 j, hui', ?_, eigen_apply hA a, eigen_apply hB j⟩
  rw [abs_sub_comm]
  exact hj

theorem absolute_gap_probability {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hM : M.IsHermitian) (eps : ℝ) (heps : 0≤eps) (v : ℝ≥0) (hv : v≠0)
    (hMeas : ∀ i, MeasurableSet (witnessedCoord M i eps)) :
    (isotropic (ι:=Fin (n+1)) v).real (absoluteGap M hM eps) ≤
      (n+1:ℝ) * n * ((Real.sqrt (2*Real.pi*v))⁻¹) * (4*eps*(n+1:ℝ)^2) := by
  have h := (measure_mono (gap_subset_coord M hM eps heps) :
    (isotropic (ι:=Fin (n+1)) v) _ ≤ _).trans (measure_iUnion_fintype_le _ _)
  have h' : (isotropic (ι:=Fin (n+1)) v) (absoluteGap M hM eps) ≤
      ((n+1:ℕ):ℝ≥0∞) * ((n:ℝ≥0∞) * (ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹) *
        ENNReal.ofReal (2*(2*eps*(n+1:ℝ)^2)))) := by
    apply h.trans
    calc
      _ ≤ ∑ _i : Fin (n+1), ((n:ℝ≥0∞) * (ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹) *
        ENNReal.ofReal (2*(2*eps*(n+1:ℝ)^2)))) := sum_le_sum (fun i _ => coordinate_probability_bound M hM i eps heps v hv (hMeas i))
      _ = _ := by simp [nsmul_eq_mul]
  rw [Measure.real]
  have h'' := ENNReal.toReal_mono (by finiteness) h'
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast, ENNReal.toReal_ofReal (show 0≤(Real.sqrt (2*Real.pi*v))⁻¹ by positivity),
    ENNReal.toReal_ofReal (show 0≤2*(2*eps*(n+1:ℝ)^2) by positivity)] at h''
  convert h'' using 1 <;> push_cast <;> ring

#print axioms absolute_gap_probability
end DiagonalGap
