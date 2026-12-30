import scripts.DefectActualPairedEntryCap
import scripts.DefectActualDeletedWardGain
/-! Literal finite-rank edge deletion on the same graph, before imposing
its old-vs-tree neighborhood accuracy. Covers both single- and double-
edge deletions. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualSpectralLog
  Vu.DefectActualSimpleSwitchRatio Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualPairedCompletion
variable {N d n : ℕ}
def mark (f : I n→Fin N) : Matrix (Fin N) (I n) ℂ:=fun v i=>if v=f i then 1 else 0
def comp (f : I n→Fin N) (A : Matrix (Fin N) (Fin N) ℂ):M (I n):=(mark f).transpose*A*(mark f)
def bond (f : I n→Fin N):M (Fin N):=((mark f)*(Vu.DefectActualPairedEntryCap.J : M (I n)) : Matrix (Fin N) (I n) ℂ)*(mark f).transpose
def old (g : RegularGraph N d) (f : I n→Fin N) (η : ℝ):M (I n):=comp f (shifted g η)⁻¹
def cut (g : RegularGraph N d) (f : I n→Fin N) (η : ℝ):M (I n):=comp f (shifted g η-bond f)⁻¹
theorem comp_apply (f : I n→Fin N) (A : M (Fin N)) (i j : I n) : comp f A i j=A (f i) (f j):=by
  simp only [comp,Matrix.mul_apply,Matrix.transpose_apply,mark,ite_mul,mul_ite,zero_mul,mul_zero,
    one_mul,mul_one,Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem bond_hermitian (f : I n→Fin N) : (bond f).IsHermitian:=by
  have hm : (mark f)ᴴ=(mark f).transpose:=by
    ext i j;simp [Matrix.conjTranspose_apply,mark]
  have hJ : (Vu.DefectActualPairedEntryCap.J:M (I n)).IsHermitian:=by
    ext i j
    by_cases he : swap i=j
    · have hh : swap j=i:=by rw [←he,swap_swap]
      simp [Matrix.conjTranspose_apply,Vu.DefectActualPairedEntryCap.J,he,hh]
    · have hh : swap j≠i:=fun h=>he ((swap_eq_iff j i).mp h).symm
      simp [Matrix.conjTranspose_apply,Vu.DefectActualPairedEntryCap.J,he,hh]
  have h:=(isHermitian_mul_mul_conjTranspose (mark f) hJ)
  rwa [hm] at h

theorem cut_equation (g : RegularGraph N d) (f : I n→Fin N) (η : ℝ) (hη : 0<η):
    cut g f η=old g f η+old g f η*Vu.DefectActualPairedEntryCap.J*cut g f η:=by
  let S:=shifted g η
  have h0 : S.det≠0:=shifted_det_nonzero g η hη
  have hB := (shifted_adjacency_hermitian g).sub (bond_hermitian f)
  have hbd : S-bond f=(g.val.adjMatrix ℂ-bond f)-((η:ℂ)*Complex.I) • (1:M (Fin N)) :=by unfold S shifted;abel
  have h1 : (S-bond f).det≠0:=by
    rw [hbd,shifted_det_eq_prod _ hB]
    exact Finset.prod_ne_zero_iff.mpr (fun i _=>shifted_eigenvalue_nonzero _ η hη)
  have he:=Vu.CompressedGreenUpdate.resolvent_left_explicit S (-bond f) S⁻¹ (S-bond f)⁻¹
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h0))
    (by rw [←sub_eq_add_neg];exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h1))
  rw [Matrix.mul_neg,Matrix.neg_mul,sub_neg_eq_add] at he
  simpa only [cut,old,comp,S,bond,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc] using
    congrArg (fun A : M (Fin N)=>(mark f).transpose*A*(mark f)) he

theorem actual_cut_cap (g : RegularGraph N d) (f : I n→Fin N) (η : ℝ) (hη : 0<η)
    (m h : ℂ) (hn : n≤2) (hh : ‖h‖≤1) (hm : ‖m‖≤1) (ht : h*(1+m*h)=m)
    (he : ∀i j,‖(shifted g η)⁻¹ (f i) (f j)-K₀ m h i j‖≤1/16) (i j : I n):
    ‖(shifted g η-bond f)⁻¹ (f i) (f j)‖≤32:=by
  have hw:=literal_cap (cut g f η) (old g f η) m h hn hh hm ht (cut_equation g f η hη)
    (by simpa only [old,comp_apply] using he) i j
  simpa only [cut,comp_apply] using hw
#print axioms bond_hermitian
#print axioms cut_equation
#print axioms actual_cut_cap
end Vu.DefectActualPairedCompletion
