import scripts.DefectActualGlobalHYCap
import scripts.DefectActualHYMarkedDeletion
import LocalLaw.SourceLocalLawIdentifiers
/-! The actual HHW/HY source statement uses an infinite-tree-extension
resolvent and a scalar-stability error. Instantiate its exact finite
reference and then directly bound all raw entries uniformly, and every
selected physical remote deletion on locally tree/separated marks. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualMarkedTreeReference
  Vu.DefectActualHYMarkedDeletion Vu.DefectActualManyEdgeCompletion Vu.DefectActualOldMarkedCavity
  Vu.DefectActualPairedEntryCap Vu.DefectKestenMcKayCavityGlue Vu.DefectActualGlobalHYCap
namespace Vu.DefectActualLiteralSourceCaps
variable {n N d:ℕ}
def error (a C:ℝ) (d N l:ℕ) (z:ℂ):ℝ:=C*scalarScale (spectralScale z) (realSourcePaperError a d N l z)
theorem literal_pairs (G:LocalLaw.RegularGraph N d) (hd:3≤d) (a C:ℝ) (l:ℕ) (z:ℂ) (hz:0<z.im)
    (h:RealSourceLocalLawAt (by omega) a l C z G) (x y:Fin N):
    ‖G.G z x y-G.P l z (semicircleRoot z) x y‖≤error a C d N l z:=by
  have htarget : (G.pairModel x y l).treeExtensionGreen (by omega) z
      (pairBallLeft G.graph x y l) (pairBallRight G.graph x y l)=G.P l z (semicircleRoot z) x y:=by
    rw [(G.pairModel x y l).treeExtensionGreen_eq_extensionGreen hd z hz]
    exact G.pairModel_P x y l (semicircleRoot z) z
  simpa only [htarget,error] using h.1 x y

theorem literal_global (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (hd:3≤d) (η:ℝ) (hη:0<η)
    (a C:ℝ) (l R:ℕ) (hR:4*l+1≤R) (hg:∀o,graphBallExcess G.val o R≤1)
    (h:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)) (x y:Fin N):
    ‖raw G ((η:ℂ)*Complex.I) x y‖≤(error a C d N l (param d η)+finiteReferenceConstant d)/factor d:=by
  have hz:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
  exact raw_uniform G hd η hη l R hR hg _ (literal_pairs G hd a C l _ hz h) x y

theorem literal_deletion (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (hd:3≤d) (η:ℝ) (hη:0<η)
    (a C:ℝ) (f:I n→Fin N) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R) (hg:∀o,graphBallExcess G.val o R≤1)
    (ht:∀i,(graphBall G.val (f i) (r+1)).IsTree) (ha:∀i,G.val.Adj (f i) (f (swap i)))
    (hf:∀i j,i≠j→swap i≠j→((4*r+1:ℕ):ℕ∞)<G.val.edist (f i) (f j))
    (h:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
    (small:(Fintype.card (I n):ℝ)*(2*err d r η (error a C d N l (param d η)))≤1/2) (i j:I n):
    ‖green (G.val.adjMatrix ℂ-edges f) ((η:ℂ)*Complex.I) (f i) (f j)-
       (if i=j then g d η else 0)‖≤8*(Fintype.card (I n):ℝ)*err d r η (error a C d N l (param d η)):=by
  have hz:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
  exact actual_remote_family G hd η hη f r l R _ ⟨hr,hR,hg,ht,ha,hf,fun i j=>literal_pairs G hd a C l _ hz h _ _⟩ small i j
#print axioms literal_pairs
#print axioms literal_global
#print axioms literal_deletion
end Vu.DefectActualLiteralSourceCaps
