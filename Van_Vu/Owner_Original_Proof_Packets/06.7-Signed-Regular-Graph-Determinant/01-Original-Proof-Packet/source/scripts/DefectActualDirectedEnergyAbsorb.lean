import scripts.DefectActualBondSelfEnergy
/-! Close the coefficient multiplying the actual directed cavity second
moment, graph by graph, rather than iterating a recursion between
different sizes. A small entrywise local-law factor is required only
in front of the inherited nonlinear term. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarDirectedRecurrence Vu.DefectActualComplexNBInverse
  Vu.DefectActualNonbacktrackingCavity Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualDirectedEnergyAbsorb
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def sumE (G:Graph N d) (F:Fin N→Fin N→ℝ):ℝ:=∑v,∑u∈G.val.neighborFinset v,F u v
theorem row (G:Graph N d) (x:Field (N:=N)) (u v:Fin N) (h:G.val.Adj u v):
    ‖B (G:LocalLaw.RegularGraph N d) x u v‖^2≤(d:ℝ)*∑w∈G.val.neighborFinset u,‖x w u‖^2:=by
  rw [complex_nb G x u v h]
  let a:=G.val.neighborFinset u
  have hsum: ‖∑w∈a.erase v,x w u‖≤∑w∈a,‖x w u‖:=(norm_sum_le _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun w _ _=>norm_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans (neighbor_sum_sq G u (fun w=>‖x w u‖))
theorem operator (G:Graph N d) (x:Field (N:=N)):
    energy (G:LocalLaw.RegularGraph N d) (B G x)≤(d:ℝ)^2*energy G x:=by
  let L:=fun u=>∑w∈G.val.neighborFinset u,‖x w u‖^2
  have hp:=Finset.sum_le_sum (s:=Finset.univ) (fun v _=>Finset.sum_le_sum (s:=G.val.neighborFinset v) (fun u hu=>
    row G x u v ((G.val.mem_neighborFinset v u).mp hu).symm))
  change energy (G:LocalLaw.RegularGraph N d) (B G x)≤∑v,∑u∈G.val.neighborFinset v,(d:ℝ)*L u at hp
  rw [neighbor_swap G (fun _ u=>(d:ℝ)*L u)] at hp
  simp only [Finset.sum_const,nsmul_eq_mul,SimpleGraph.card_neighborFinset_eq_degree,G.property.degree_eq,
    ←Finset.mul_sum] at hp
  exact hp.trans_eq (by change (d:ℝ)*((d:ℝ)*energy (G:LocalLaw.RegularGraph N d) x)=_;ring)
theorem absorb (G:Graph N d) (η:ℝ) (hη:0<η) (hg:Vu.DefectActualComplexNBInverse.good G)
    (x:Field (N:=N)) (A:Fin N→Fin N→ℝ) (δ:ℝ)
    (hR:∀u v,G.val.Adj u v→‖x u v+((cavityU d η)^2:ℝ)*B G x u v‖^2≤A u v+δ^2*‖B G x u v‖^2)
    (hs:Vu.DefectActualNativeNBInverse.factor d*δ^2*(d:ℝ)^2≤1/2):
    energy (G:LocalLaw.RegularGraph N d) x≤2*Vu.DefectActualNativeNBInverse.factor d*sumE G A:=by
  let r:=fun u v=>x u v+((cavityU d η)^2:ℝ)*B G x u v
  have hw:=hg η hη x r (fun _ _ _=>rfl)
  have hh:=Finset.sum_le_sum (s:=Finset.univ) (fun v _=>Finset.sum_le_sum (s:=G.val.neighborFinset v) (fun u hu=>
    hR u v ((G.val.mem_neighborFinset v u).mp hu).symm))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hh
  change energy (G:LocalLaw.RegularGraph N d) r≤sumE G A+δ^2*energy G (B G x) at hh
  have hF:0≤Vu.DefectActualNativeNBInverse.factor d:=by unfold Vu.DefectActualNativeNBInverse.factor;positivity
  have hE:0≤energy (G:LocalLaw.RegularGraph N d) x:=by unfold energy;positivity
  have hi:=operator G x
  have h₁:=mul_le_mul_of_nonneg_left (hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left hi (sq_nonneg δ)) _)) hF
  have h₂:=mul_le_mul_of_nonneg_right hs hE
  nlinarith only [hw,h₁,h₂]
#print axioms row
#print axioms operator
#print axioms absorb
end Vu.DefectActualDirectedEnergyAbsorb
