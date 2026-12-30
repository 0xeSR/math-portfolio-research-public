import scripts.DefectActualPhysicalCrossJet
import scripts.DefectActualCompressionEnergy
/-! Actual iid Ward energy of the four-terminal off-block. The factor eight
is exact: each of four bit-pairs occurs in two transverse orientations. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualOldOnlyWard Vu.DefectActualRegularSwitchLaw Vu.DefectActualSourceRescaling
 Vu.DefectActualManyEdgeCompletion Vu.DefectActualVariableRemoteBlocks Vu.DefectActualPairedEntryCap
 Vu.DefectActualConditionalSwitchDrift Vu.DefectActualWeightedCross Vu.DefectActualEdgeResolventMoments
 Vu.DefectActualMesoscopicCompression Vu.DefectActualRestrictedTraceTest Vu.DefectActualSimpleSwitchRatio
 Vu.DefectActualCompressionEnergy Vu.DefectActualEdgeWard Vu.DefectOrientedCovariance
namespace Vu.DefectActualPhysicalCrossEnergy
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def energy (s:Proposal N d) (η:ℝ):ℝ:=
  let A:=box (v₂ s) (raw (graphOf s) ((η:ℂ)*Complex.I))
  ∑i,∑j,‖(A-cutBase A) i j‖^2
theorem exact_energy (G:Graph N d) (η:ℝ) (hη:0<η) (hd:0<d):
  (𝔼 s:Pair G,energy (mk G s) η)=8*((signal G η).im/((N:ℝ)*η)):=by
  let A:=fun s:Pair G=>box (v₂ (mk G s)) (raw G ((η:ℂ)*Complex.I))
  let V:=fun (s:Pair G)=>A s-cutBase (A s)
  have cross(s:Pair G)(a b:Bool):V s (0,a) (1,b)=C G η a b s.1 s.2:=by
    simp only [V,Matrix.sub_apply,cutBase,Vu.DefectActualVariableRemoteBlocks.diag,show (0:Fin 2)≠1 by decide,if_false,sub_zero,A,box_entry]
    cases a <;> cases b <;> rfl
  have rev(s:Pair G)(a b:Bool):V s (1,b) (0,a)=V s (0,a) (1,b):=by
    simp only [V,Matrix.sub_apply,cutBase,Vu.DefectActualVariableRemoteBlocks.diag,show (0:Fin 2)≠1 by decide,show (1:Fin 2)≠0 by decide,if_false,sub_zero,A,box_entry]
    exact shifted_inverse_symmetric G η _ _
  have same(s:Pair G)(u:Fin 2)(a b:Bool):V s (u,a) (u,b)=0:=by
    simp [V,cutBase,Vu.DefectActualVariableRemoteBlocks.diag,Vu.DefectActualVariableRemoteBlocks.row]
  have hw(a b:Bool):(𝔼 s:Pair G,‖C G η a b s.1 s.2‖^2)=(signal G η).im/((N:ℝ)*η):=by
    rw [real_prod];simp only [Complex.sq_norm];exact actual_cross_ward G hd η hη a b
  change (𝔼 s:Pair G, ∑i,∑j,‖V s i j‖^2)=_
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,same,norm_zero,zero_pow (by decide : 2≠0),add_zero,zero_add,rev,cross,Finset.expect_add_distrib,hw]
  ring
#print axioms exact_energy
end Vu.DefectActualPhysicalCrossEnergy
