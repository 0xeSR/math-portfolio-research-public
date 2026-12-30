import scripts.DefectActualStarDirectedRecurrence
/-! Identify the forcing in the nonbacktracking inverse with *literal*
single-star offdiagonal entries and true same-bond Schur products. Every
identity is a resolvent of the original regular graph and an explicitly
deleted adjacency, not an independent cavity assumption. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualCavityPivot Vu.DefectActualGraphCavityPivot Vu.DefectActualStarDirectedRecurrence
  Vu.DefectActualComplexNBInverse Vu.DefectKestenMcKayCavityGlue Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualBondSelfEnergy
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def cutR (G:Graph N d) (z:ℂ) (u v:Fin N):Matrix (Fin N) (Fin N) ℂ:=green ((cutG G.val u v).adjMatrix ℂ) z
def diag (G:Graph N d) (z:ℂ) (u v:Fin N):ℂ:=cutR G z u v u u
def corr (G:Graph N d) (z:ℂ) (u v:Fin N):ℂ:=cutR G z u v u v*cutR G z u v v u/cutR G z u v v v
def adjacentErr (G:Graph N d) (z:ℂ) (u v:Fin N):ℂ:=
   (∑y∈pred G u v,∑x∈(pred G u v).erase y,minor (G.val.adjMatrix ℂ) z u x y)-
     (∑w∈pred G u v,corr G z w u)
theorem herm (G:SimpleGraph (Fin N)) [DecidableRel G.Adj]:(G.adjMatrix ℂ).IsHermitian:=by
  ext i j;simp [Matrix.conjTranspose_apply,SimpleGraph.adjMatrix_apply,G.adj_comm]
theorem exchange (G:Graph N d) (u v:Fin N):cutG G.val u v=cutG G.val v u:=by
  unfold cutG;rw [SimpleGraph.edge_comm u v]
theorem diagonal_minor (G:Graph N d) (z:ℂ) (hz:0<z.im) (u w:Fin N) (hw:w≠u):
    minor (G.val.adjMatrix ℂ) z u w w=diag G z w u-corr G z w u:=by
  have he:deletedMatrix ((cutG G.val w u).adjMatrix ℂ) u=deletedMatrix (G.val.adjMatrix ℂ) u:=by
    rw [exchange G w u,same_minor]
  simp only [minor,dif_pos hw]
  rw [←he,green_deleted_vertex _ (herm _) z hz u]
  rfl
theorem exact_inverse (G:Graph N d) (z:ℂ) (hz:0<z.im) (u v:Fin N) (huv:G.val.Adj u v):
    (diag G z u v)⁻¹ = -z-diagSum G (diag G z) u v-adjacentErr G z u v:=by
  let S:=pred G u v
  let Q:=minor (G.val.adjMatrix ℂ) z u
  have hw(y:Fin N)(hy:y∈S):Q y y=diag G z y u-corr G z y u:=by
    have hn:y∈G.val.neighborFinset u:=Finset.mem_of_mem_erase hy
    exact diagonal_minor G z hz u y ((G.val.mem_neighborFinset u y).mp hn).ne.symm
  have hsplit(y:Fin N)(hy:y∈S):(∑x∈S,Q x y)=(∑x∈S.erase y,Q x y)+(diag G z y u-corr G z y u):=by
    rw [←hw y hy];exact (Finset.sum_erase_add S (fun x=>Q x y) hy).symm
  have total:=Finset.sum_congr (s₁:=S) rfl hsplit
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib] at total
  have h:=cavity_pivot G.val u v huv z hz
  change (diag G z u v)⁻¹=-z-∑y∈S,∑x∈S,Q x y at h
  rw [h,total]
  dsimp only [adjacentErr,diagSum,S,Q];ring
theorem physical_residual (G:Graph N d) (η:ℝ) (hη:0<η) (u v:Fin N) (huv:G.val.Adj u v) (hd:3≤d)
    (H δ:ℝ) (hH:‖g d η‖≤H) (hδ:‖diag G ((η:ℂ)*Complex.I) u v-g d η‖≤δ):
    let z:=(η:ℂ)*Complex.I
    let x:=fun i j=>diag G z i j-g d η
    ‖x u v+((cavityU d η)^2:ℝ)*B (G:LocalLaw.RegularGraph N d) x u v‖≤
       (H^2+H*δ)*‖adjacentErr G z u v‖+H*δ*‖B (G:LocalLaw.RegularGraph N d) x u v‖:=by
  intro z x
  have hz:0<z.im:=by simpa only [z,Complex.mul_im,Complex.I_im,Complex.I_re,Complex.ofReal_im,Complex.ofReal_re,mul_one,mul_zero,add_zero] using hη
  have ha:diag G z u v≠0:=green_diagonal_ne_zero _ (herm _) z hz u
  apply actual_edge G u v huv η hd hη (diag G z) ha (adjacentErr G z u v) H δ hH hδ
  simpa only [z,neg_mul] using exact_inverse G z hz u v huv
#print axioms exact_inverse
#print axioms physical_residual
end Vu.DefectActualBondSelfEnergy
