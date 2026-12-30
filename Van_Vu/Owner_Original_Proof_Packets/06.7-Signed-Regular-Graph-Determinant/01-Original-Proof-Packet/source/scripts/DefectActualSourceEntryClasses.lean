import scripts.DefectActualCenteredTwoHop
import scripts.DefectActualLiteralSourceCaps
/-! Every old entry in the root/neighbor/remote Schur comparison has
one of four literal source references, on the *same* physical height:
diagonal m, incident -mh, same-root distance two mh², and separated 0. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualSourceRescaling Vu.DefectKestenMcKayCavityGlue Vu.DefectActualShortPatchReference
  Vu.DefectActualPairPatchGeometry Vu.DefectActualTreeCavityNormalization Vu.DefectActualLiteralSourceCaps
  Vu.DefectActualCenteredTwoHop Vu.DefectActualHYMarkedDeletion
namespace Vu.DefectActualSourceEntryClasses
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
variable (G:Graph N d) (hd:3≤d) (η:ℝ) (hη:0<η) (a C:ℝ) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R)
  (hg:∀o,graphBallExcess G.val o R≤1)
  (hsrc:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
local notation "eps" =>error a C d N l (param d η)
local notation "m₀" =>center d η
local notation "h₀" =>g d η
local notation "z" =>param d η
local notation "K" =>raw G ((η:ℂ)*Complex.I)
include hd hη in
theorem scale_entry (i j:Fin N) (v:ℂ) (ε:ℝ)
    (hh:‖LocalLaw.RegularGraph.G (N:=N) (d:=d) G z i j-(factor d:ℂ)*v‖≤Vu.DefectActualMarkedTreeReference.gap d z r ε):
    ‖K i j-v‖≤err d r η ε:=by
  have hrw:LocalLaw.RegularGraph.G (N:=N) (d:=d) G z=(factor d:ℂ) • K:=source_raw G ((η:ℂ)*Complex.I) hd (by simpa [Complex.mul_im] using hη)
  rw [hrw,Matrix.smul_apply,smul_eq_mul,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (factor_pos d hd)] at hh
  exact (le_div_iff₀ (factor_pos d hd)).mpr (by simpa only [mul_comm] using hh)
include hd hη in
theorem positive:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
include hr hR hg hsrc hη in
theorem diagonal (x:Fin N) (tx:(graphBall G.val x (r+1)).IsTree):‖K x x-m₀‖≤err d r η eps:=by
  apply scale_entry G hd η hη r
  let G':LocalLaw.RegularGraph N d:=G
  have hz:=positive hd η hη
  have hh:=raw_reference_gap G' hd z hz r l R hr hR (fun o=>(hg o).trans (finiteOmega_positive d hd))
    x x (near_acyclic G.val x x r 1 (by simp) tx) eps (literal_pairs G' hd a C l z hz hsrc x x)
  have heq:model G' z r x x=Vu.DefectActualMarkedTreeReference.m d z:=by
    unfold model Vu.DefectActualMarkedTreeReference.m
    rw [show pairBallLeft G'.graph x x r=pairBallRight G'.graph x x r from Subtype.ext rfl];simp
  rw [heq,normalized_center d η hd hη] at hh;exact hh
include hr hR hg hsrc hη in
theorem incident (x y:Fin N) (ha:G.val.Adj x y) (tx:(graphBall G.val x (r+1)).IsTree):
    ‖K x y-(-m₀*h₀)‖≤err d r η eps:=by
  apply scale_entry G hd η hη r
  let G':LocalLaw.RegularGraph N d:=G
  have hz:=positive hd η hη
  have hh:=raw_reference_gap G' hd z hz r l R hr hR (fun o=>(hg o).trans (finiteOmega_positive d hd)) x y
    (near_acyclic G.val x y r 1 (SimpleGraph.edist_eq_one_iff_adj.mpr ha).le tx) eps (literal_pairs G' hd a C l z hz hsrc x y)
  have he:(pairBallGraph G'.graph x y r).Adj (pairBallLeft G'.graph x y r) (pairBallRight G'.graph x y r):=ha
  have hmodel:model G' z r x y= -Vu.DefectActualMarkedTreeReference.m d z*Vu.DefectActualMarkedTreeReference.h d z:=by
    simp [model,Vu.DefectActualMarkedTreeReference.m,Vu.DefectActualMarkedTreeReference.h,forestKernelColumn,he.reachable,SimpleGraph.dist_eq_one_iff_adj.mpr he]
  rw [hmodel,normalized_center d η hd hη,normalized_edge d η hd hη] at hh
  rw [show -(↑(factor d)*m₀)*h₀=(factor d:ℂ)*(-m₀*h₀) by ring] at hh
  exact hh
include hr hR hg hsrc hη in
theorem second (x u y:Fin N) (hr1:1≤r) (hx:G.val.Adj x u) (hy:G.val.Adj u y) (hxy:x≠y)
    (tx:(graphBall G.val u (r+1)).IsTree):‖K x y-m₀*h₀^2‖≤err d r η eps:=by
  apply scale_entry G hd η hη r
  have hz:=positive hd η hη
  have hh:=centered_two_hop (G:LocalLaw.RegularGraph N d) hd z hz r l R hr1 hr hR hg x u y hx hy hxy tx eps
    (literal_pairs _ hd a C l z hz hsrc x y)
  rwa [normalized_center d η hd hη,normalized_edge d η hd hη,mul_assoc] at hh
include hr hR hg hsrc hη in
theorem distant (x y:Fin N) (hx:((4*r+1:ℕ):ℕ∞)<G.val.edist x y):‖K x y‖≤err d r η eps:=by
  have hz:=positive hd η hη
  have hh:=far_actual (G:LocalLaw.RegularGraph N d) hd z hz r l R hr hR hg x y hx eps (literal_pairs _ hd a C l z hz hsrc x y)
  simpa only [sub_zero] using scale_entry G hd η hη r x y 0 eps (by simpa only [mul_zero,sub_zero] using hh)
#print axioms diagonal
#print axioms incident
#print axioms second
#print axioms distant
end Vu.DefectActualSourceEntryClasses
