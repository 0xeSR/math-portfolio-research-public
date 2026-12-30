import scripts.DefectActualOldOnlyWard
/-! Rank two restoration of the second edge on *literal ill-conditioned
deletions*. These exact identities avoid a separate inverse-tail estimate,
before applying the four-terminal Ward comparison. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualOldOnlyWard Vu.DefectActualDeletedWardGain Vu.DefectActualFourTerminalFactor
  Vu.DefectActualRegularSwitchLaw Vu.DefectUniformGraphEndpoint Vu.DefectActualPairedCompletion
  Vu.DefectActualDeletedPairComparison Vu.DefectActualSimpleSwitchRatio Vu.DefectActualSpectralLog
namespace Vu.DefectActualOneEdgeGluing
variable {N d : ℕ}
abbrev raw (s : Proposal N d) (η : ℝ):=shifted (graphOf s) η
def once (s : Proposal N d) (η : ℝ):=raw s η-bond (v₁ s)
def twice (s : Proposal N d) (η : ℝ):=raw s η-bond (v₂ s)
def Y (s : Proposal N d) (η : ℝ):B2:=blk (P s) (once s η)⁻¹ (Q s)
def W (s : Proposal N d) (η : ℝ):B2:=blk (Q s) (twice s η)⁻¹ (P s)
def V (s : Proposal N d) (η : ℝ):B2:=blk (P s) (twice s η)⁻¹ (P s)
theorem cut_nonsing {n : ℕ} (g : RegularGraph N d) (f : Vu.DefectActualPairedEntryCap.I n→Fin N)
    (η : ℝ) (hη : 0<η) : (shifted g η-bond f).det≠0:=by
  have h:= (shifted_adjacency_hermitian g).sub (bond_hermitian f)
  rw [show shifted g η-bond f=(g.val.adjMatrix ℂ-bond f)-((η:ℂ)*Complex.I) • (1:Matrix (Fin N) (Fin N) ℂ)
    by unfold shifted;abel,shifted_det_eq_prod _ h]
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>shifted_eigenvalue_nonzero _ η hη)
theorem full_plus (A T : Matrix (Fin N) (Fin N) ℂ) (h : A.det≠0) (h' : (A-T).det≠0):
    (A-T)⁻¹=A⁻¹+A⁻¹*T*(A-T)⁻¹:=by
  have he:=Vu.CompressedGreenUpdate.resolvent_left_explicit A (-T) A⁻¹ (A-T)⁻¹
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h))
    (by rw [←sub_eq_add_neg];exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h'))
  simpa only [Matrix.mul_neg,Matrix.neg_mul,sub_neg_eq_add] using he
theorem first_equation (s : Proposal N d) (η : ℝ) (hη : 0<η):
    Y s η=X s η+K₁ s η*J₂*Y s η:=by
  have h:=full_plus (raw s η) (bond (v₁ s)) (shifted_det_nonzero _ _ hη)
    (cut_nonsing _ _ _ hη)
  simpa only [Y,K₁,X,blk,P,Q,once,raw,bond_one,Matrix.mul_assoc,Matrix.mul_add,Matrix.add_mul,
    Vu.DefectActualWeightedCross.resolvent] using congrArg (fun A=>(P s).transpose*A*(Q s)) h
theorem first_factor (s : Proposal N d) (η : ℝ) (hη : 0<η):
    Y s η=(L s η)⁻¹*X s η:=by
  have h:=first_equation s η hη
  have hg : L s η*Y s η=X s η:=by
    change (1-K₁ s η*J₂)*Y s η=_
    rw [Matrix.sub_mul,Matrix.one_mul]
    exact sub_eq_iff_eq_add.mpr h
  have hw:=congrArg ((L s η)⁻¹*·) hg
  change (L s η)⁻¹*(L s η*Y s η)=(L s η)⁻¹*X s η at hw
  rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (single_inverse s η hη).1),
    Matrix.one_mul] at hw
  exact hw
theorem second_equation (s : Proposal N d) (η : ℝ) (hη : 0<η):
    V s η=D₁ s η+Y s η*J₂*W s η:=by
  have hT : once s η-Q s*J₂*(Q s).transpose=twice s η:=by
    unfold once twice;rw [bond_two,bond_one];abel
  have h:=full_plus (once s η) (Q s*J₂*(Q s).transpose) (cut_nonsing _ _ _ hη)
    (by rw [hT];exact cut_nonsing _ _ _ hη)
  rw [hT] at h
  simpa only [V,D₁,Y,W,once,blk,raw,Matrix.mul_assoc,Matrix.mul_add,Matrix.add_mul]
    using congrArg (fun A=>(P s).transpose*A*(P s)) h
theorem single_difference (s : Proposal N d) (η : ℝ) (hη : 0<η):
    D₁ s η-V s η= -((L s η)⁻¹*X s η*(J₂*W s η)):=by
  rw [second_equation s η hη,first_factor s η hη,Matrix.mul_assoc ((L s η)⁻¹*X s η) J₂ (W s η)]
  abel
#print axioms first_factor
#print axioms second_equation
#print axioms single_difference
end Vu.DefectActualOneEdgeGluing
