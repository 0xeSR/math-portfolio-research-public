import scripts.DefectActualStarEdgeMatrix
/-! The actual exterior switched adjacency is the exact two successive
physical matrix operations used in the stochastic remainder and the
reinsertion Ward lemmas, on the same retained finite vertex type. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualReinsertionWard Vu.DefectActualStarSurgery Vu.DefectActualStarDegreeBalance
  Vu.DefectActualStarRestrictedAdjacency Vu.DefectActualStarEdgeMatrix
namespace Vu.DefectActualSwitchedExterior
variable {n N d j:ℕ}
local notation "sw" => Vu.DefectActualPairedEntryCap.swap
theorem restricted {V:Type*} [Fintype V] [DecidableEq V] (S:Set V) (f:I n→S):
    (edges (fun k=>(f k).val)).submatrix Subtype.val Subtype.val=edges f:=by
  ext x y
  have h1:=through (1:M V) (1:M V) (fun k=>(f k).val) x.val y.val
  have h2:=through (1:M S) (1:M S) f x y
  simp only [Matrix.one_mul,Matrix.mul_one,Matrix.one_apply,←Subtype.ext_iff] at h1
  simp only [Matrix.one_mul,Matrix.mul_one,Matrix.one_apply] at h2
  exact h1.trans h2.symm
def outsideSite (m:Marks N d j) (e:Fin n≃Fin j×Fin d) (S:Set (Fin N))
    (hf:∀k,chartSite m e k∈S) (k:I n):S:=⟨chartSite m e k,hf k⟩
theorem exterior_remote (m:Marks N d j) (e:Fin n≃Fin j×Fin d) (S:Set (Fin N))
    (hinj:Function.Injective (chartSite m e)) (hk:∀k,chartSite m e k∈S):
    ((remote m).adjMatrix ℂ).submatrix (Subtype.val:S→Fin N) Subtype.val=edges (outsideSite m e S hk):=by
  rw [←chart_graph m e,←actual_matrix (chartSite m e) hinj]
  exact restricted S (outsideSite m e S hk)

theorem actual (G:SimpleGraph (Fin N)) (m:Marks N d j) (e:Fin n≃Fin j×Fin d)
    (old:fam m≤G) (fresh:∀v w,(fam (rev m)).Adj v w→¬G.Adj v w)
    (hi:Function.Injective (chartSite m e)) (hi':Function.Injective (chartSite (rev m) e))
    (hk:∀k,chartSite m e k∉roots m) (hk':∀k,chartSite (rev m) e k∉roots m):
    let S:=(roots m)ᶜ
    let v:S→Fin N:=Subtype.val
    ((toggled G m).adjMatrix ℂ).submatrix v v=(G.adjMatrix ℂ).submatrix v v-
      edges (outsideSite m e S hk)+edges (outsideSite (rev m) e S hk'):=by
  dsimp only
  rw [actual_minor G m old fresh,exterior_remote m e (roots m)ᶜ hi hk,
    exterior_remote (rev m) e (roots m)ᶜ hi' hk']
#print axioms restricted
#print axioms actual
end Vu.DefectActualSwitchedExterior
