import scripts.DefectActualPhysicalLinearCoordinates
import scripts.DefectActualPhysicalCrossJet
/-! Identify the ten named perturbations with the complete symmetric
4x4 compression. No entry is discarded, even within the old edges. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualOldMarkedCavity Vu.DefectKestenMcKayCavityGlue Vu.DefectActualPairedEntryCap
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps Vu.DefectActualSourceRescaling
 Vu.DefectActualOldOnlyWard Vu.DefectActualOrdinaryRejection Vu.DefectActualDeletedPairComparison
 Vu.DefectActualManyEdgeCompletion Vu.DefectActualFullDeletionLinearization
 Vu.DefectActualAlternateRational Vu.DefectActualAlternateLinearMean Vu.DefectAlternateNumeratorJet
namespace Vu.DefectActualCompressedCoordinates
variable {N d:ℕ}
abbrev Block:=Vu.DefectActualFullDeletionLinearization.Block
def old (s:Proposal N d) (η:ℝ):Block:=fun i j=>raw (graphOf s) ((η:ℂ)*Complex.I) (v₂ s i) (v₂ s j)
def V (s:Proposal N d) (η:ℝ):Block:=old s η-K₀ (center d η) (g d η)
def cut (s:Proposal N d) (η:ℝ):Block:=fun i j=>deletedGreen η (deleted s) (v₂ s i) (v₂ s j)
theorem symm (s:Proposal N d) (η:ℝ) (i j:I 2):V s η i j=V s η j i:=by
  unfold V;rw [Matrix.sub_apply,Matrix.sub_apply]
  have hr:old s η i j=old s η j i:=shifted_inverse_symmetric (graphOf s) η .. 
  rw [hr];congr 1
  rcases i with ⟨i,u⟩;rcases j with ⟨j,v⟩;fin_cases i <;> fin_cases j <;> cases u <;> cases v <;> rfl
theorem coords (s:Proposal N d) (η:ℝ):
    Vu.DefectActualPhysicalLinearCoordinates.coords (V s η)=dev s η (center d η) (p₀ d η):=by
  funext k;rw [Vu.DefectActualAlternateAcceptedRemainder.entry]
  fin_cases k <;> rfl
theorem cap (B:Block) (hB:∀i j,B i j=B j i):
   score B≤16*‖Vu.DefectActualPhysicalLinearCoordinates.coords B‖:=by
  let x:=Vu.DefectActualPhysicalLinearCoordinates.coords B
  have hv(i j:I 2):∃k:Fin 10,B i j=x k:=by
    rcases i with ⟨i,ii⟩;rcases j with ⟨j,jj⟩
    fin_cases i <;> fin_cases j <;> cases ii <;> cases jj <;>
      first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩ | exact ⟨6,rfl⟩ | exact ⟨7,rfl⟩ | exact ⟨8,rfl⟩ | exact ⟨9,rfl⟩ |
              exact ⟨2,hB ..⟩ | exact ⟨5,hB ..⟩ | exact ⟨6,hB ..⟩ | exact ⟨7,hB ..⟩ | exact ⟨8,hB ..⟩ | exact ⟨9,hB ..⟩
  calc
    score B≤∑_i:I 2,∑_j:I 2,‖x‖:=by
      apply Finset.sum_le_sum;intro i _;apply Finset.sum_le_sum;intro j _;obtain ⟨k,h⟩:=hv i j;rw [h];exact norm_le_pi_norm x k
    _=16*‖x‖:=by simp [I];ring
theorem equation (s:Proposal N d) (η:ℝ) (hη:0<η) (ha:Admissible s):
    cut s η=old s η+old s η*Vu.DefectActualPairedEntryCap.J*cut s η:=by
  let G:=graphOf s;let z:ℂ:=(η:ℂ)*Complex.I;let f:=v₂ s
  have hdg:G.val.adjMatrix ℂ-edges f=(deleted s).adjMatrix ℂ:=by
    rw [Vu.DefectActualFourTerminalFactor.deleted_adj s ha]
    exact congrArg (fun M=>(graphOf s).val.adjMatrix ℂ-M) (Vu.DefectActualOldOnlyWard.bond_two s)
  have hw:=actual_equation (G.val.adjMatrix ℂ) (Vu.DefectActualSpectralLog.shifted_adjacency_hermitian G) z
     (by simpa [z,Complex.mul_im] using hη) f
  rw [hdg] at hw
  have hA:box f (LocalLaw.green (G.val.adjMatrix ℂ) z)=old s η:=by ext i j;rw [box_entry];rfl
  have hD:box f (LocalLaw.green ((deleted s).adjMatrix ℂ) z)=cut s η:=by ext i j;rw [box_entry];rfl
  rw [hA,hD] at hw;exact hw
#print axioms symm
#print axioms coords
#print axioms cap
#print axioms equation
end Vu.DefectActualCompressedCoordinates
