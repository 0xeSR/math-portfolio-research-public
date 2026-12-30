import scripts.DefectActualNonbacktrackingCavity
import scripts.DefectActualSpectralLog
import LocalLaw.GraphModel
import Mathlib.LinearAlgebra.Matrix.PosDef
/-! A lower bound for the eigenvalue enumeration of the *actual* HY
normalized complex graph implies the real raw-adjacency coercivity
required by the nonbacktracking cavity equations. -/
noncomputable section
open Matrix
open scoped BigOperators Classical ComplexOrder
open Vu.DefectActualSpectralLog Vu.DefectActualNonbacktrackingCavity Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualBottomRayleigh
variable {N d : ℕ}
theorem shifted_psd {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) (t : ℝ) (ht : ∀i,t≤hA.eigenvalues i) :
    (A-(t:ℂ) • (1:Matrix n n ℂ)).PosSemidef := by
  let U : Matrix n n ℂ:=hA.eigenvectorUnitary
  let D:=Matrix.diagonal (fun i=>(hA.eigenvalues i:ℂ)-(t:ℂ))
  have hD : D.PosSemidef:=Matrix.posSemidef_diagonal_iff.mpr (fun i=>by
    rw [←Complex.ofReal_sub,Complex.zero_le_real];exact sub_nonneg.mpr (ht i))
  have hU : U*star U=1:=unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hdiag : star U*(A-(t:ℂ) • (1:Matrix n n ℂ))*U=D:=
    shifted_diagonalization A hA (t:ℂ)
  have hh : U*D*star U=A-(t:ℂ) • (1:Matrix n n ℂ):=by
    rw [←hdiag,←Matrix.mul_assoc,←Matrix.mul_assoc,hU,Matrix.one_mul,Matrix.mul_assoc,hU,Matrix.mul_one]
  rw [←hh]
  exact hD.mul_mul_conjTranspose_same U

theorem raw_rayleigh (g : RegularGraph N d) (t : ℝ) (hd : 3≤d)
    (ht : ∀ i,t≤(LocalLaw.RegularGraph.H_hermitian (N:=N) (d:=d) g).eigenvalues i)
    (l : Fin N→ℝ) :
    (Real.sqrt ((d:ℝ)-1)*t)*vnorm2 l ≤ ∑ v,l v*(∑ u ∈ g.val.neighborFinset v,l u) := by
  let S:=Real.sqrt ((d:ℝ)-1)
  let L:=fun v : Fin N=>(l v:ℂ)
  have hs : 0<S:=by
    dsimp [S]
    apply Real.sqrt_pos.mpr
    have hd' : (3:ℝ)≤d:=by exact_mod_cast hd
    linarith
  have HH:=shifted_psd _ (LocalLaw.RegularGraph.H_hermitian (N:=N) (d:=d) g) t ht
  have h:=HH.2 L
  change 0≤dotProduct (star L) ((((S⁻¹:ℝ):ℂ) • (g.val.adjMatrix ℂ)-
    (t:ℂ) • (1:Matrix (Fin N) (Fin N) ℂ)) *ᵥ L) at h
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,Matrix.smul_mulVec_assoc,Matrix.one_mulVec] at h
  have hh : (dotProduct (star L) ((((S⁻¹:ℝ):ℂ) • (g.val.adjMatrix ℂ *ᵥ L))-(t:ℂ) • L))=
      ((S⁻¹*(∑ v,l v*(∑ u ∈ g.val.neighborFinset v,l u))-t*vnorm2 l:ℝ):ℂ) := by
    simp only [dotProduct,L,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,SimpleGraph.adjMatrix_mulVec_apply,vnorm2,
      Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,
      Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring_nf
    simp only [Finset.mul_sum,←mul_assoc]
    ring
  rw [hh,Complex.zero_le_real] at h
  have hl:=mul_le_mul_of_nonneg_left (sub_nonneg.mp h) hs.le
  dsimp [S] at *
  simpa only [←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul] using hl
#print axioms shifted_psd
#print axioms raw_rayleigh
end Vu.DefectActualBottomRayleigh
