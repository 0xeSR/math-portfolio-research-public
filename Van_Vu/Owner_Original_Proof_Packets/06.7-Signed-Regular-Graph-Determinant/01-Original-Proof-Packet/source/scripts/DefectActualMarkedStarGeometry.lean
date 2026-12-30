import scripts.DefectActualSwitchedExterior
import scripts.DefectActualTwoSidedStarBudget
import scripts.DefectActualLiteralSourceCaps
/-! Resolve the old-entry HY geometry for the *actual sampled* remote edges
from the combined root/tail event whose integrated failure probability was
proved. The head of an edge is not separately sampled or declared a tree. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarWitness Vu.DefectActualStarEdgeMatrix
  Vu.DefectActualAnchorSeparation Vu.DefectActualCommonStarGeometry
namespace Vu.DefectActualMarkedStarGeometry
variable {n N d j:ℕ}
abbrev idx (n:ℕ):=Vu.DefectActualPairedEntryCap.I n
local notation "sw" => Vu.DefectActualPairedEntryCap.swap
theorem tree_move (G:SimpleGraph (Fin N)) (r:ℕ) (o x:Fin N) (hx:G.edist o x≤1)
    (ht:(graphBall G o (r+1)).IsTree):(graphBall G x r).IsTree:=by
  let f:graphBall G x r →g graphBall G o (r+1):=
    {toFun:=fun v=>⟨v.val,by
       have hh:=(G.edist_triangle (u:=o) (v:=x) (w:=v.val)).trans (add_le_add hx v.property)
       simpa [Nat.cast_add,add_comm] using hh⟩
     map_rel':=fun h=>h}
  have hi:Function.Injective f:=fun _ _ h=>Subtype.ext (congrArg (fun t:graphBallVertices G o (r+1)=>t.val) h)
  refine ⟨graphBall_connected G x r,?_⟩
  intro a p hp;exact ht.IsAcyclic (p.map f) (hp.map hi)
theorem shift_far (G:SimpleGraph (Fin N)) (r:ℕ) (o p x y:Fin N) (hx:G.edist o x≤1)
    (hy:G.edist y p≤1) (hfar:((4*r+5:ℕ):ℕ∞)<G.edist o p): ((4*r+1:ℕ):ℕ∞)<G.edist x y:=by
  apply lt_of_not_ge;intro hh
  have hb: G.edist x p≤((4*r+1:ℕ):ℕ∞)+1:=(G.edist_triangle (u:=x) (v:=y) (w:=p)).trans (add_le_add hh hy)
  have hc: G.edist o p≤1+(((4*r+1:ℕ):ℕ∞)+1):=(G.edist_triangle (u:=o) (v:=x) (w:=p)).trans (add_le_add hx hb)
  exact (not_le_of_gt hfar) (hc.trans (by exact_mod_cast (show 1+(4*r+1+1)≤4*r+5 by omega)))

variable (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (t:Coordinates G j) (e:Fin n≃Fin j×Fin d)
def f:idx n→Fin N:=chartSite (pack G t).val e
def tail (u:Fin n):Fin N:=(t.2.2 (e u).1 (e u).2).1
theorem step (i:idx n):G.val.edist (tail G t e i.1) (f G t e i)≤1:=by
  rcases i with ⟨u,k⟩;cases k
  · change G.val.edist (tail G t e u) (tail G t e u)≤1;simp
  · exact (SimpleGraph.edist_eq_one_iff_adj.mpr (t.2.2 (e u).1 (e u).2).2.property).le
theorem mates (i:idx n):G.val.Adj (f G t e i) (f G t e (sw i)):=by
  rcases i with ⟨u,k⟩;cases k
  · exact (t.2.2 (e u).1 (e u).2).2.property
  · exact (t.2.2 (e u).1 (e u).2).2.property.symm
theorem trees (r:ℕ) (ht:avoids G (nonTreeCenters G.val (r+2)) t) (i:idx n):
    (graphBall G.val (f G t e i) (r+1)).IsTree:=by
  apply tree_move G.val (r+1) (tail G t e i.1) _ (step G t e i)
  have hh:=ht.2 (e i.1).1 (e i.1).2
  simpa [nonTreeCenters,tail] using hh
theorem separated (r:ℕ) (hf:far G t (4*r+5)) (i k:idx n) (h₀:i≠k) (h₁:sw i≠k):
    ((4*r+1:ℕ):ℕ∞)<G.val.edist (f G t e i) (f G t e k):=by
  have hdiff:i.1≠k.1:=by
    rcases i with ⟨u,b⟩;rcases k with ⟨v,c⟩;intro eq;change u=v at eq;subst v
    cases b <;> cases c <;> first | exact h₀ rfl | exact h₁ rfl
  have hindex:(Sum.inr (e k.1):Vu.DefectActualAnchorSeparation.I d j)≠Sum.inr (e i.1):=
    fun h=>hdiff (e.injective (Sum.inr.inj h)).symm
  have hh:((4*r+5:ℕ):ℕ∞)<G.val.edist (tail G t e i.1) (tail G t e k.1):=by
    apply lt_of_not_ge;intro hb
    exact hf (.inr (e i.1)) (.inr (e k.1)) ⟨hindex,hb⟩
  exact shift_far G.val r _ _ _ _ (step G t e i) (by rw [G.val.edist_comm];exact step G t e k) hh
#print axioms tree_move
#print axioms shift_far
#print axioms trees
#print axioms separated
end Vu.DefectActualMarkedStarGeometry
