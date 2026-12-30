import scripts.DefectActualStarDegreeBalance
import scripts.DefectActualManyEdgeCompletion
/-! Literal identity of the switched *root-principal* adjacency matrix:
after restricting out every old/new root, only old remote b-a deletion
and new remote b-n insertion survive. The destination graph is the
actual toggled simple graph. -/
noncomputable section
open Matrix
open scoped BigOperators Classical symmDiff
open Vu.DefectActualStarSurgery Vu.DefectActualStarDegreeBalance
namespace Vu.DefectActualStarRestrictedAdjacency
variable {N d j:ℕ}
def roots (m:Marks N d j):Set (Fin N):=Set.range m.root
def remote (m:Marks N d j):SimpleGraph (Fin N):=familyGraph
  (fun p:Fin j×Fin d=>m.b p.1 p.2) (fun p:Fin j×Fin d=>m.a p.1 p.2)
theorem kept_fam (m:Marks N d j) (x y:Fin N) (hx:x∉roots m) (hy:y∉roots m):
    (fam m).Adj x y↔(remote m).Adj x y:=by
  unfold fam remote familyGraph
  simp only [SimpleGraph.fromEdgeSet_adj,Set.mem_range]
  constructor
  · rintro ⟨⟨⟨i,k,b⟩,h⟩,hxy⟩
    cases b
    · have hp:s(m.root i,m.n i k)=s(x,y):=h
      rcases Sym2.eq_iff.mp hp with he|he
      · exact False.elim (hx ⟨i,he.1⟩)
      · exact False.elim (hy ⟨i,he.1⟩)
    · exact ⟨⟨(i,k),h⟩,hxy⟩
  · rintro ⟨⟨⟨i,k⟩,h⟩,hxy⟩;exact ⟨⟨(i,k,true),h⟩,hxy⟩
theorem entry (G:SimpleGraph (Fin N)) (m:Marks N d j)
    (old:fam m≤G) (fresh:∀v w,(fam (rev m)).Adj v w→¬G.Adj v w)
    (x y:Fin N) (hx:x∉roots m) (hy:y∉roots m):
    (toggled G m).adjMatrix ℂ x y=G.adjMatrix ℂ x y-(remote m).adjMatrix ℂ x y+
      (remote (rev m)).adjMatrix ℂ x y:=by
  have hc:=cut_change G m old fresh x y
  have ho:=kept_fam m x y hx hy
  have hn:=kept_fam (rev m) x y hx hy
  simp only [SimpleGraph.adjMatrix_apply]
  by_cases hG:G.Adj x y <;> by_cases hO:(remote m).Adj x y <;> by_cases hN:(remote (rev m)).Adj x y
  all_goals first | (exfalso;exact (fresh x y (hn.mpr (by assumption))) (by assumption))
                  | (exfalso;exact (show ¬G.Adj x y by assumption) (old (ho.mpr (by assumption))))
                  | (simp [hc,ho,hn,hG,hO,hN])
theorem actual_minor (G:SimpleGraph (Fin N)) (m:Marks N d j)
    (old:fam m≤G) (fresh:∀v w,(fam (rev m)).Adj v w→¬G.Adj v w):
    let v:((roots m)ᶜ:Set (Fin N))→Fin N:=Subtype.val
    ((toggled G m).adjMatrix ℂ).submatrix v v=(G.adjMatrix ℂ).submatrix v v-
      ((remote m).adjMatrix ℂ).submatrix v v+((remote (rev m)).adjMatrix ℂ).submatrix v v:=by
  dsimp only;ext x y
  exact entry G m old fresh x.val y.val x.property y.property
#print axioms kept_fam
#print axioms actual_minor
end Vu.DefectActualStarRestrictedAdjacency
