import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic
open Finset
open scoped InnerProductSpace
namespace DiagonalGap
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def basisVec {n : ℕ} (i : Fin n) : V n :=
  WithLp.toLp 2 (fun j : Fin n => if j=i then (1:ℝ) else 0)

lemma inner_basis_left {n : ℕ} (i : Fin n) (u : V n) :
    ⟪basisVec i,u⟫_ℝ = u i := by
  rw [PiLp.inner_apply]
  change (∑ j : Fin n, u j * (if j=i then (1:ℝ) else 0)) = u i
  simp [mul_ite]
lemma inner_basis_right {n : ℕ} (i : Fin n) (u : V n) :
    ⟪u,basisVec i⟫_ℝ = u i := by
  rw [real_inner_comm]
  exact inner_basis_left i u

lemma coordinate_variation_identity {n : ℕ} (A : V n →L[ℝ] V n)
    (hs : ∀ u v, ⟪A u,v⟫_ℝ=⟪u,A v⟫_ℝ)
    (i : Fin n) (u v : V n) (t s lam mu : ℝ)
    (hu : A u + (t*u i) • basisVec i = lam • u)
    (hv : A v + (s*v i) • basisVec i = mu • v) :
    (t-s)*u i*v i = (lam-mu)*⟪u,v⟫_ℝ := by
  have h1 := congrArg (fun z : V n => ⟪z,v⟫_ℝ) hu
  have h2 := congrArg (fun z : V n => ⟪u,z⟫_ℝ) hv
  simp only [inner_add_left, real_inner_smul_left,inner_basis_left] at h1
  simp only [inner_add_right, real_inner_smul_right,inner_basis_right] at h2
  rw [hs u v] at h1
  nlinarith

theorem diagonal_fiber_diameter {n : ℕ} (A : V n →L[ℝ] V n)
    (hs : ∀ u v, ⟪A u,v⟫_ℝ=⟪u,A v⟫_ℝ)
    (i : Fin n) (u v : V n) (t s lam mu nu eps eta : ℝ)
    (heta : 0<eta) (heps : 0≤eps)
    (hnu : ‖u‖=1) (hnv : ‖v‖=1) (hcu : eta≤|u i|) (hcv : eta≤|v i|)
    (hlam : |lam-nu|≤eps) (hmu : |mu-nu|≤eps)
    (hu : A u + (t*u i) • basisVec i = lam • u)
    (hv : A v + (s*v i) • basisVec i = mu • v) :
    |t-s| ≤ 2*eps/eta^2 := by
  have hi := coordinate_variation_identity A hs i u v t s lam mu hu hv
  have hab := congrArg abs hi
  simp only [abs_mul] at hab
  have hgap : |lam-mu|≤2*eps := by
    calc
      |lam-mu| = |(lam-nu)-(mu-nu)| := by congr 1; ring
      _ ≤ |lam-nu|+|mu-nu| := abs_sub _ _
      _ ≤ _ := by linarith
  have hinner := abs_real_inner_le_norm u v
  rw [hnu,hnv,one_mul] at hinner
  have hupper : |t-s| * |u i| * |v i| ≤ 2*eps := by
    rw [hab]
    simpa using mul_le_mul hgap hinner (abs_nonneg _) (by positivity : 0≤2*eps)
  have h1 := mul_le_mul hcu hcv heta.le (abs_nonneg (u i))
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (t-s))
  apply (le_div_iff₀ (by positivity : 0<eta^2)).mpr
  nlinarith only [hupper,h2]

lemma exists_large_coordinate {n : ℕ} (hn : 0<n) (u : V n) (hu : ‖u‖=1) :
    ∃ i : Fin n, 1/(n:ℝ) ≤ |u i| := by
  classical
  by_contra! hh
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have hsmall (i : Fin n) : (u i)^2 < (1/(n:ℝ))^2 := by
    have h := sq_lt_sq' (show -(1/(n:ℝ)) < |u i| by linarith [abs_nonneg (u i),show 0 < (1/(n:ℝ)) by positivity]) (hh i)
    simpa only [sq_abs] using h
  have hsum : (∑ i : Fin n, (u i)^2) < ∑ _i : Fin n, (1/(n:ℝ))^2 := by
    haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    exact sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hsmall i)
  rw [← EuclideanSpace.real_norm_sq_eq u,hu,one_pow] at hsum
  simp [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hbound : (n:ℝ)*(1/(n:ℝ))^2 ≤ 1 := by
    have h : (1:ℝ)/(n:ℝ) ≤ 1 := (div_le_iff₀ hn').mpr (by simpa using hn1)
    calc
      _ = 1/(n:ℝ) := by field_simp
      _ ≤ _ := h
  simp only [one_div,inv_pow] at hbound
  linarith

#print axioms diagonal_fiber_diameter
#print axioms exists_large_coordinate
end DiagonalGap
