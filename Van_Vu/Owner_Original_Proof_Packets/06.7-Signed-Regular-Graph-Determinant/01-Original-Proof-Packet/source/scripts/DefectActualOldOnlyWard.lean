import scripts.DefectActualPairedCompletion
/-! The within-old-edge Ward gain, with *only old regular graph entry
accuracy* in its analytic assumption. No cap or invertibility assumption
on either deleted graph. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualPairedEntryCap Vu.DefectActualPairedCompletion Vu.DefectActualDeletedWardGain
  Vu.DefectActualFourTerminalFactor Vu.DefectActualDeletedPairComparison Vu.DefectActualRegularSwitchLaw
  Vu.DefectActualWeightedCross Vu.DefectActualSimpleSwitchRatio Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualOldOnlyWard
variable {N d : ℕ}
def v₁ (s : Proposal N d) (i : I 1):Fin N:=if i.2 then b s else a s
def v₂ (s : Proposal N d) (i : I 2):Fin N:=
  if i.1=0 then (if i.2 then b s else a s) else (if i.2 then e s else c s)
def P (s : Proposal N d):=selector (a s) (b s)
def Q (s : Proposal N d):=selector (c s) (e s)
abbrev J₂:=Vu.DefectActualFourTerminalFactor.J
theorem bond_one (s : Proposal N d) : bond (v₁ s)=P s*J₂*(P s).transpose:=by
  ext u v
  simp [bond,mark,v₁,P,selector,Vu.DefectActualPairedEntryCap.J,Vu.DefectActualPairedEntryCap.swap,Matrix.mul_apply,
    Matrix.transpose_apply,J₂,Vu.DefectActualFourTerminalFactor.J,Fintype.sum_prod_type,
    Fintype.sum_bool,Fin.sum_univ_two,Fin.sum_univ_one]
  ring
theorem bond_two (s : Proposal N d) : bond (v₂ s)=P s*J₂*(P s).transpose+Q s*J₂*(Q s).transpose:=by
  ext u v
  simp [bond,mark,v₂,P,Q,selector,Vu.DefectActualPairedEntryCap.J,Vu.DefectActualPairedEntryCap.swap,Matrix.mul_apply,
    Matrix.transpose_apply,J₂,Vu.DefectActualFourTerminalFactor.J,Fintype.sum_prod_type,
    Fintype.sum_bool,Fin.sum_univ_two]
  ring
theorem old_one (s : Proposal N d) (η : ℝ) (m h : ℂ)
    (he : ∀ i j,‖(shifted (graphOf s) η)⁻¹ (v₂ s i) (v₂ s j)-K₀ m h i j‖≤1/16)
    (i j : I 1) : ‖(shifted (graphOf s) η)⁻¹ (v₁ s i) (v₁ s j)-K₀ m h i j‖≤1/16:=by
  rcases i with ⟨i,u⟩;rcases j with ⟨j,v⟩
  fin_cases i;fin_cases j
  simpa [v₁,v₂,K₀,Matrix.one_apply,Vu.DefectActualPairedEntryCap.J,Vu.DefectActualPairedEntryCap.swap] using
    he (0,u) (0,v)
def D₁ (s : Proposal N d) (η : ℝ):B2:=blk (P s) (shifted (graphOf s) η-bond (v₁ s))⁻¹ (P s)
def K₁ (s : Proposal N d) (η : ℝ):B2:=blk (P s) (resolvent (graphOf s) η) (P s)
def D₂ (s : Proposal N d) (η : ℝ):B2:=blk (Q s) (deletedGreen η (deleted s)) (Q s)
theorem single_equation (s : Proposal N d) (η : ℝ) (hη : 0<η):
    D₁ s η=K₁ s η+K₁ s η*J₂*D₁ s η:=by
  have h:=cut_equation (graphOf s) (v₁ s) η hη
  ext i j
  let tag:=fun k : Fin 2=>decide (k≠0)
  have hw:=congrArg (fun M : Vu.DefectActualEntryCap.M (I 1)=>M (0,tag i) (0,tag j)) h
  fin_cases i <;> fin_cases j <;>
    simp [D₁,K₁,P,blk_entry,cut,old,Vu.DefectActualPairedCompletion.comp_apply,v₁,tag,Vu.DefectActualPairedEntryCap.J,Vu.DefectActualPairedEntryCap.swap,
      J₂,Vu.DefectActualFourTerminalFactor.J,Matrix.mul_apply,Fintype.sum_prod_type,
      Fintype.sum_bool,Fin.sum_univ_two,Fin.sum_univ_one,pos,Vu.DefectActualWeightedCross.resolvent] at hw ⊢ <;> linear_combination hw
theorem single_inverse (s : Proposal N d) (η : ℝ) (hη : 0<η):
    IsUnit (L s η) ∧ (L s η)⁻¹=1+D₁ s η*J₂:=by
  have h:=single_equation s η hη
  have hh : L s η*(1+D₁ s η*J₂)=1:=by
    change (1-K₁ s η*J₂)*(1+D₁ s η*J₂)=1
    have hz : D₁ s η-K₁ s η-K₁ s η*J₂*D₁ s η=0:=by rw [sub_sub];exact sub_eq_zero.mpr h
    calc
      _=1+(D₁ s η-K₁ s η-K₁ s η*J₂*D₁ s η)*J₂:=by noncomm_ring
      _=_:=by rw [hz,zero_mul,add_zero]
  have hd:=congrArg Matrix.det hh
  rw [Matrix.det_mul,Matrix.det_one] at hd
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_eq_one _ _ hd),Matrix.inv_eq_right_inv hh⟩
theorem deleted_double (s : Proposal N d) (hs : Admissible s) (η : ℝ):
    deletedGreen η (deleted s)=(shifted (graphOf s) η-bond (v₂ s))⁻¹:=by
  unfold deletedGreen shifted
  rw [bond_two,deleted_adj s hs]
  congr 1
  unfold P Q J₂
  abel
#print axioms bond_one
#print axioms bond_two
#print axioms single_inverse
#print axioms deleted_double
end Vu.DefectActualOldOnlyWard
