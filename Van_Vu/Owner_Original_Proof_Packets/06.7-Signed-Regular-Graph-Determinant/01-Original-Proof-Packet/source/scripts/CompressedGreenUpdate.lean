import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NoncommRing

/-! Exact finite matrix update and finite compression difference.
All inverse facts are proved from explicit inverse equations. No locality,
operator norm bound, analytic interpolation, or assumed matrix Woodbury
identity is used. The two rectangular factors need not be square or adjoints.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace Vu.CompressedGreenUpdate

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- First resolvent equation from the old left and the new right inverse. -/
theorem resolvent_left_explicit (A D G H : Matrix V V ℂ)
    (hG : G * A = 1) (hH : (A + D) * H = 1) :
    H = G - G * D * H := by
  have h : G * (A + D) * H = G := by
    rw [Matrix.mul_assoc, hH, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.add_mul, hG, Matrix.one_mul] at h
  exact eq_sub_iff_add_eq.mpr h

/-- Second resolvent equation from the old right and the new left inverse. -/
theorem resolvent_right_explicit (A D G H : Matrix V V ℂ)
    (hG : A * G = 1) (hH : H * (A + D) = 1) :
    H = G - H * D * G := by
  have h : H * (A + D) * G = G := by
    rw [hH, Matrix.one_mul]
  have h0 : H * A * G = H := by rw [Matrix.mul_assoc, hG, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.add_mul, h0] at h
  exact eq_sub_iff_add_eq.mpr h

def compression (U : Matrix V I ℂ) (P : Matrix I V ℂ) (G : Matrix V V ℂ) :
    Matrix I I ℂ := P * G * U

theorem compressed_update_equations
    (A G H : Matrix V V ℂ) (U : Matrix V I ℂ) (P : Matrix I V ℂ) (C : Matrix I I ℂ)
    (hGl : G * A = 1) (hGr : A * G = 1)
    (hHl : H * (A + U * C * P) = 1) (hHr : (A + U * C * P) * H = 1) :
    let K := compression U P G
    let Knew := compression U P H
    Knew = K - K * C * Knew ∧ Knew = K - Knew * C * K := by
  dsimp only [compression]
  constructor
  · have h := congrArg (fun M : Matrix V V ℂ => P * M * U)
      (resolvent_left_explicit A (U * C * P) G H hGl hHr)
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using h
  · have h := congrArg (fun M : Matrix V V ℂ => P * M * U)
      (resolvent_right_explicit A (U * C * P) G H hGr hHl)
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using h

/-- The factor on the left of the compressed update has the literal inverse
1 − Knew C, whenever the first compressed resolvent equation holds. -/
theorem left_factor_inverse (K C Knew : Matrix I I ℂ)
    (h : Knew = K - K * C * Knew) :
    (1 + K * C)⁻¹ = 1 - Knew * C := by
  apply Matrix.inv_eq_right_inv
  have hz : K - Knew - K * C * Knew = 0 := by
    rw [sub_sub]
    exact sub_eq_zero.mpr (eq_sub_iff_add_eq.mp h).symm
  calc
    _ = 1 + (K - Knew - K * C * Knew) * C := by noncomm_ring
    _ = _ := by rw [hz, zero_mul, add_zero]

/-- The opposite factor also has literal inverse 1 − C Knew. -/
theorem right_factor_inverse (K C Knew : Matrix I I ℂ)
    (h : Knew = K - K * C * Knew) :
    (1 + C * K)⁻¹ = 1 - C * Knew := by
  apply Matrix.inv_eq_right_inv
  have hz : K - Knew - K * C * Knew = 0 := by
    rw [sub_sub]
    exact sub_eq_zero.mpr (eq_sub_iff_add_eq.mp h).symm
  calc
    _ = 1 + C * (K - Knew - K * C * Knew) := by noncomm_ring
    _ = _ := by rw [hz, mul_zero, add_zero]

/-- The actual compression is exactly the update map with the indicated
factor ordering (no commutativity between K and C). -/
theorem compression_update_map (K C Knew : Matrix I I ℂ)
    (hl : Knew = K - K * C * Knew) (hr : Knew = K - Knew * C * K) :
    Knew = (1 + K * C)⁻¹ * K ∧ Knew = K * (1 + C * K)⁻¹ := by
  constructor
  · rw [left_factor_inverse K C Knew hl]
    calc
      Knew = K - Knew * C * K := hr
      _ = _ := by noncomm_ring
  · rw [right_factor_inverse K C Knew hl]
    calc
      Knew = K - K * C * Knew := hl
      _ = _ := by noncomm_ring

/-- Exact full finite-rank inverse update, valid even when C is singular.
The matrix A and its perturbed version are represented by actual inverses. -/
theorem full_green_update
    (A G H : Matrix V V ℂ) (U : Matrix V I ℂ) (P : Matrix I V ℂ) (C : Matrix I I ℂ)
    (hGl : G * A = 1) (hGr : A * G = 1)
    (hHl : H * (A + U * C * P) = 1) (hHr : (A + U * C * P) * H = 1) :
    H = G - G * U * C * (1 + compression U P G * C)⁻¹ * P * G := by
  obtain ⟨hl, hr⟩ := compressed_update_equations A G H U P C hGl hGr hHl hHr
  have hfactor := left_factor_inverse (compression U P G) C (compression U P H) hl
  have hPGH : P * H = (1 - compression U P H * C) * P * G := by
    have h := congrArg (fun M : Matrix V V ℂ => P * M)
      (resolvent_right_explicit A (U * C * P) G H hGr hHl)
    simpa only [compression, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] using h
  have hPGH' : P * H = (1 + compression U P G * C)⁻¹ * P * G := by
    rwa [hfactor]
  calc
    H = G - G * (U * C * P) * H := resolvent_left_explicit A (U * C * P) G H hGl hHr
    _ = G - (G * U * C) * (P * H) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hPGH']; simp only [Matrix.mul_assoc]

/-- Specialization to the ordinary nonsingular inverses. -/
theorem full_green_update_inv
    (A : Matrix V V ℂ) (U : Matrix V I ℂ) (P : Matrix I V ℂ) (C : Matrix I I ℂ)
    (hA : IsUnit A) (hB : IsUnit (A + U * C * P)) :
    (A + U * C * P)⁻¹ =
      A⁻¹ - A⁻¹ * U * C * (1 + compression U P A⁻¹ * C)⁻¹ * P * A⁻¹ :=
  full_green_update A A⁻¹ (A + U * C * P)⁻¹ U P C
    (Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det _).mp hA))
    (Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp hA))
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hB))
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB))

/-- The finite difference identity in its most direct form, using explicit
left and right equations for the two outputs. -/
theorem update_difference_explicit (K K' C X Y L R : Matrix I I ℂ)
    (hX : (1 + K * C) * X = K) (hY : Y * (1 + C * K') = K')
    (hL : L * (1 + K * C) = 1) (hR : (1 + C * K') * R = 1) :
    X - Y = L * (K - K') * R := by
  calc
    X - Y = L * ((1 + K * C) * (X - Y) * (1 + C * K')) * R := by
      simp only [← Matrix.mul_assoc, hL, Matrix.one_mul]
      rw [Matrix.mul_assoc (X - Y) (1 + C * K') R, hR, Matrix.mul_one]
    _ = L * (((1 + K * C) * X) * (1 + C * K') - (1 + K * C) * (Y * (1 + C * K'))) * R := by
      noncomm_ring
    _ = L * (K * (1 + C * K') - (1 + K * C) * K') * R := by rw [hX, hY]
    _ = L * (K - K') * R := by noncomm_ring

def updateMap (K C : Matrix I I ℂ) : Matrix I I ℂ := (1 + K * C)⁻¹ * K

/-- The left updated equation follows from the explicit inverse property. -/
theorem updateMap_left (K C : Matrix I I ℂ) (h : IsUnit (1 + K * C)) :
    (1 + K * C) * updateMap K C = K := by
  unfold updateMap
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h), Matrix.one_mul]

/-- The right updated equation follows from the same left factor being
invertible, not an extra assumption. -/
theorem updateMap_right (K C : Matrix I I ℂ) (h : IsUnit (1 + K * C)) :
    updateMap K C * (1 + C * K) = K := by
  unfold updateMap
  calc
    _ = (1 + K * C)⁻¹ * ((1 + K * C) * K) := by noncomm_ring
    _ = _ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h),
      Matrix.one_mul]

theorem updateMap_sub_left (K C : Matrix I I ℂ) (h : IsUnit (1 + K * C)) :
    updateMap K C = K - K * C * updateMap K C := by
  have he := updateMap_left K C h
  rw [Matrix.add_mul, Matrix.one_mul] at he
  exact eq_sub_iff_add_eq.mpr he

theorem updateMap_sub_right (K C : Matrix I I ℂ) (h : IsUnit (1 + K * C)) :
    updateMap K C = K - updateMap K C * C * K := by
  have he := updateMap_right K C h
  rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc] at he
  exact eq_sub_iff_add_eq.mpr he

/-- Exact finite difference (no path connecting K and K' needed). Invertibility
of the left factors alone suffices; the right factor inverse follows
algebraically from the left update equation. -/
theorem updateMap_difference (K K' C : Matrix I I ℂ)
    (hK : IsUnit (1 + K * C)) (hK' : IsUnit (1 + K' * C)) :
    updateMap K C - updateMap K' C =
      (1 + K * C)⁻¹ * (K - K') * (1 + C * K')⁻¹ := by
  have hY := updateMap_sub_left K' C hK'
  have hi := right_factor_inverse K' C (updateMap K' C) hY
  have hR : (1 + C * K') * (1 + C * K')⁻¹ = 1 := by
    rw [hi]
    have hz : K' - updateMap K' C - K' * C * updateMap K' C = 0 := by
      rw [sub_sub]
      exact sub_eq_zero.mpr (eq_sub_iff_add_eq.mp hY).symm
    calc
      _ = 1 + C * (K' - updateMap K' C - K' * C * updateMap K' C) := by noncomm_ring
      _ = _ := by rw [hz, mul_zero, add_zero]
  exact update_difference_explicit K K' C (updateMap K C) (updateMap K' C)
    (1 + K * C)⁻¹ (1 + C * K')⁻¹
    (updateMap_left K C hK) (updateMap_right K' C hK')
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hK)) hR


/-- Same difference directly for two actual updated compressions: this
factorization exposes the two actual inverse factors without any
unconditioned interpolation point. -/
theorem actual_compression_difference (K K' C X Y : Matrix I I ℂ)
    (hXl : X = K - K * C * X) (hXr : X = K - X * C * K)
    (hYl : Y = K' - K' * C * Y) (hYr : Y = K' - Y * C * K') :
    X - Y = (1 - X * C) * (K - K') * (1 - C * Y) := by
  have hx : (1 + K * C) * X = K := by
    rw [Matrix.add_mul, Matrix.one_mul]
    exact eq_sub_iff_add_eq.mp hXl
  have hy : Y * (1 + C * K') = K' := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]
    exact eq_sub_iff_add_eq.mp hYr
  have hXzero : K - X - X * C * K = 0 := by
    rw [sub_sub]
    exact sub_eq_zero.mpr (eq_sub_iff_add_eq.mp hXr).symm
  have hYzero : K' - Y - K' * C * Y = 0 := by
    rw [sub_sub]
    exact sub_eq_zero.mpr (eq_sub_iff_add_eq.mp hYl).symm
  have hL : (1 - X * C) * (1 + K * C) = 1 := by
    calc
      _ = 1 + (K - X - X * C * K) * C := by noncomm_ring
      _ = _ := by rw [hXzero, zero_mul, add_zero]
  have hR : (1 + C * K') * (1 - C * Y) = 1 := by
    calc
      _ = 1 + C * (K' - Y - K' * C * Y) := by noncomm_ring
      _ = _ := by rw [hYzero, mul_zero, add_zero]
  exact update_difference_explicit K K' C X Y _ _ hx hy hL hR

#print axioms actual_compression_difference

#print axioms compressed_update_equations
#print axioms left_factor_inverse
#print axioms right_factor_inverse
#print axioms compression_update_map
#print axioms full_green_update_inv
#print axioms updateMap_difference

end Vu.CompressedGreenUpdate
