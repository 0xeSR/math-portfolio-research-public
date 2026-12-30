import scripts.DefectActualCavityPivot
import scripts.DefectActualCappedEdgeMoment
/-! Original SimpleGraph single-bond cavity: removing the observed
vertex kills the bond deletion identically. Off-root entries in the
self energy are therefore those of the original root-principal minor,
not a cavity-law substitute. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualCavityPivot Vu.DefectActualCappedEdgeMoment Vu.DefectActualRegularSwitchLaw
  Vu.DefectActualFourTerminalFactor Vu.DefectActualPairedCompletion Vu.DefectActualPairedEntryCap
  Vu.DefectActualSpectralLog
namespace Vu.DefectActualGraphCavityPivot
variable {V:Type*} [Fintype V] [DecidableEq V] {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem shift_vanishes (H:Matrix V V ℂ) (z:ℂ) (u:V):
    let S:=spectralMatrix H z
    let R:=minor H z u
    (S*R*S) u u=(H*R*H) u u:=by
  intro S R
  simp only [Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro i _
  by_cases hi:i=u
  · subst i;simp [R,minor]
  · by_cases hj:j=u
    · subst j;simp [R,minor]
    · simp [S,spectralMatrix,Matrix.one_apply,hi,hj,Ne.symm hi]
theorem graph_pivot (G:SimpleGraph V) [DecidableRel G.Adj] (z:ℂ) (hz:0<z.im) (u:V):
    (green (G.adjMatrix ℂ) z u u)⁻¹=
    -z-∑y∈G.neighborFinset u,∑x∈G.neighborFinset u,minor (G.adjMatrix ℂ) z u x y:=by
  have hH:(G.adjMatrix ℂ).IsHermitian:=by
    ext i j;simp [Matrix.conjTranspose_apply,SimpleGraph.adjMatrix_apply,G.adj_comm]
  have hh:=pivot _ hH z hz u
  dsimp only at hh;rw [shift_vanishes] at hh
  simpa only [spectralMatrix,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    if_true,mul_one,(G.isAdjMatrix_adjMatrix ℂ).apply_diag u,zero_sub,
    SimpleGraph.mul_adjMatrix_apply,SimpleGraph.adjMatrix_mul_apply] using hh
def cutG (G:SimpleGraph V) (u v:V):SimpleGraph V:=G\SimpleGraph.edge u v
omit [Fintype V] [DecidableEq V] in
theorem cut_kept (G:SimpleGraph V) (u v:V) (x y:{w:V//w≠u}):
    (cutG G u v).Adj x.val y.val ↔ G.Adj x.val y.val:=by
  simp only [cutG,SimpleGraph.sdiff_adj,SimpleGraph.edge_adj]
  simp [x.property,y.property]
omit [Fintype V] [DecidableEq V] in
theorem same_minor (G:SimpleGraph V) [DecidableRel G.Adj] (u v:V) :
    let H:=(cutG G u v).adjMatrix ℂ
    deletedMatrix H u=deletedMatrix (G.adjMatrix ℂ) u:=by
  intro H;ext x y
  simp only [deletedMatrix,Matrix.submatrix_apply,H,SimpleGraph.adjMatrix_apply,cut_kept]
theorem same_padded (G:SimpleGraph V) [DecidableRel G.Adj] (u v:V) (z:ℂ):
    minor ((cutG G u v).adjMatrix ℂ) z u=minor (G.adjMatrix ℂ) z u:=by
  ext x y;unfold minor
  split <;> first | (split <;> first | rfl | rw [same_minor]) | rfl
theorem cut_neighbors (G:SimpleGraph V) [DecidableRel G.Adj] (u v:V) (huv:G.Adj u v):
    (cutG G u v).neighborFinset u=(G.neighborFinset u).erase v:=by
  ext w
  simp only [SimpleGraph.mem_neighborFinset,Finset.mem_erase,cutG,SimpleGraph.sdiff_adj,SimpleGraph.edge_adj]
  have hne:=huv.ne
  constructor
  · rintro ⟨h,e⟩
    exact ⟨fun he=>e ⟨Or.inl ⟨trivial,he⟩,h.ne⟩,h⟩
  · rintro ⟨h,hg⟩
    exact ⟨hg,fun he=>he.1.elim (fun e=>h e.2) (fun e=>hne e.1)⟩
theorem cavity_pivot (G:SimpleGraph V) [DecidableRel G.Adj] (u v:V) (huv:G.Adj u v) (z:ℂ) (hz:0<z.im):
    (green ((cutG G u v).adjMatrix ℂ) z u u)⁻¹=
      -z-∑y∈(G.neighborFinset u).erase v,∑x∈(G.neighborFinset u).erase v,minor (G.adjMatrix ℂ) z u x y:=by
  rw [graph_pivot (cutG G u v) z hz u,cut_neighbors G u v huv,same_padded]
#print axioms graph_pivot
#print axioms same_minor
#print axioms cavity_pivot
end Vu.DefectActualGraphCavityPivot
