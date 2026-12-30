import scripts.DefectActualPairPatchGeometry
import scripts.DefectActualManyEdgeCompletion
/-! A separated family of actual oriented edges has the exact old tree
compression needed by the finite-rank deletion lemma. Source reference
tails are paid once, uniformly over every number of marked edges. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualPairedEntryCap Vu.DefectActualShortPatchReference Vu.DefectActualPairPatchGeometry
namespace Vu.DefectActualMarkedTreeReference
variable {n N d : ℕ}
def h (d : ℕ) (z : ℂ):ℂ:=semicircleRoot z*treeEdgeWeight d
def m (d : ℕ) (z : ℂ):ℂ:=kestenMcKayTransform d (semicircleRoot z) z
def gap (d : ℕ) (z : ℂ) (r : ℕ) (ε : ℝ):ℝ:=ε+referenceRadiusConstant d*physicalTransfer d z^(2*r)
theorem actual_marked (g : LocalLaw.RegularGraph N d) (hd : 3≤d) (z : ℂ) (hz : 0<z.im)
    (f:I n→Fin N) (r l R : ℕ) (hr : r≤l) (hR : 4*l+1≤R) (hg : ∀o,graphBallExcess g.graph o R≤1)
    (ht : ∀i,(graphBall g.graph (f i) (r+1)).IsTree) (ha : ∀i,g.graph.Adj (f i) (f (swap i)))
    (hf : ∀i j, i≠j → swap i≠j → ((4*r+1:ℕ):ℕ∞)<g.graph.edist (f i) (f j))
    (ε : ℝ) (he : ∀i j,‖g.G z (f i) (f j)-g.P l z (semicircleRoot z) (f i) (f j)‖≤ε)
    (i j : I n):
    ‖g.G z (f i) (f j)-K₀ (m d z) (h d z) i j‖≤gap d z r ε:=by
  by_cases hij : i=j
  · subst j
    have hac:=near_acyclic g.graph (f i) (f i) r 1 (by simp) (ht i)
    have hh:=raw_reference_gap g hd z hz r l R hr hR (fun o=>(hg o).trans (finiteOmega_positive d hd)) (f i) (f i) hac ε (he i i)
    have heq : model g z r (f i) (f i)=m d z:=by
      unfold model m
      rw [show pairBallLeft g.graph (f i) (f i) r=pairBallRight g.graph (f i) (f i) r from Subtype.ext rfl]
      simp
    rw [heq] at hh
    simpa [K₀,Vu.DefectActualPairedEntryCap.J,swap_ne] using hh
  · by_cases hs : swap i=j
    · have ha':g.graph.Adj (f i) (f j):=hs ▸ ha i
      have hac:=near_acyclic g.graph (f i) (f j) r 1
        (by rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha'];simp) (ht i)
      have hh:=raw_reference_gap g hd z hz r l R hr hR (fun o=>(hg o).trans (finiteOmega_positive d hd)) (f i) (f j) hac ε (he i j)
      have ha'' : (pairBallGraph g.graph (f i) (f j) r).Adj
        (pairBallLeft g.graph (f i) (f j) r) (pairBallRight g.graph (f i) (f j) r):=ha'
      simpa [K₀,Matrix.one_apply,Vu.DefectActualPairedEntryCap.J,hij,hs,model,m,h,forestKernelColumn,
        ha''.reachable,SimpleGraph.dist_eq_one_iff_adj.mpr ha''] using hh
    · have hh:=far_actual g hd z hz r l R hr hR hg (f i) (f j) (hf i j hij hs) ε (he i j)
      simpa [K₀,Matrix.one_apply,Vu.DefectActualPairedEntryCap.J,hij,hs,gap] using hh
#print axioms actual_marked
end Vu.DefectActualMarkedTreeReference
