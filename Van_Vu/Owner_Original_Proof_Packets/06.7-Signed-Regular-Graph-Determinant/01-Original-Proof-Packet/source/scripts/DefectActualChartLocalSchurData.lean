import scripts.DefectActualSourceEntryClasses
import scripts.DefectActualAcceptedExterior
/-! Old physical root/first-neighbor Schwarz data on the literal marked
law, paid solely by the same avoids/far event and pinned uniform source.
These are not assumptions about arbitrary data on a modified graph. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarLabels Vu.DefectActualStarRestrictedAdjacency
  Vu.DefectActualStarWitness Vu.DefectActualCommonStarGeometry Vu.DefectActualMarkedStarGeometry
  Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualLiteralSourceCaps
  Vu.DefectActualHYMarkedDeletion Vu.DefectActualSourceEntryClasses Vu.DefectKestenMcKayCavityGlue
namespace Vu.DefectActualChartLocalSchurData
variable {N d j:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
variable (G:Graph N d) (t:Coordinates G j)
def root (i:Fin j):Fin N:=(m G t).root i
def nbr (i:Fin j) (k:Fin d):Fin N:=(m G t).n i k
theorem adj (i:Fin j) (k:Fin d):G.val.Adj (root G t i) (nbr G t i k):=(t.2.1 i k).property
theorem apart (r:ℕ) (hf:far G t (4*r+5)) (u v:Label d j) (hne:u≠v) (x y:Fin N)
    (hx:G.val.edist (left G t u) x≤1) (hy:G.val.edist y (left G t v)≤1):
    ((4*r+1:ℕ):ℕ∞)<G.val.edist x y:=by
  apply shift_far G.val r _ _ _ _ hx hy
  apply lt_of_not_ge;intro hh;exact hf u v ⟨Ne.symm hne,hh⟩
theorem root_tree (r:ℕ) (ha:avoids G (nonTreeCenters G.val (r+2)) t) (i:Fin j):
    (graphBall G.val (root G t i) (r+1)).IsTree:=by
  apply tree_move G.val (r+1) (root G t i) _ (by simp)
  simpa [nonTreeCenters,root,m,pack] using ha.1 i
theorem nbr_tree (r:ℕ) (ha:avoids G (nonTreeCenters G.val (r+2)) t) (i:Fin j) (k:Fin d):
    (graphBall G.val (nbr G t i k) (r+1)).IsTree:=by
  apply tree_move G.val (r+1) (root G t i) _ (SimpleGraph.edist_eq_one_iff_adj.mpr (adj G t i k)).le
  simpa [nonTreeCenters,root,m,pack] using ha.1 i
variable (hd:3≤d) (η:ℝ) (hη:0<η) (a C:ℝ) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R)
  (hg:∀o,graphBallExcess G.val o R≤1) (ha:avoids G (nonTreeCenters G.val (r+2)) t) (hf:far G t (4*r+5))
  (hz:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d))
local notation "K" =>raw G ((η:ℂ)*Complex.I)
local notation "m₀" =>center d η
local notation "h₀" =>g d η
local notation "δ" =>err d r η (error a C d N l (param d η))
include hr hR hg ha hf hz hη in
theorem root_kernel (i u:Fin j):‖K (root G t i) (root G t u)-(if i=u then m₀ else 0)‖≤δ:=by
  by_cases he:i=u
  · subst u;rw [if_pos rfl];exact diagonal G hd η hη a C r l R hr hR hg hz _ (root_tree G t r ha i)
  · rw [if_neg he,sub_zero];apply distant G hd η hη a C r l R hr hR hg hz
    exact apart G t r hf (.inl i) (.inl u) (fun h=>he (Sum.inl.inj h)) _ _ (by change G.val.edist (root G t i) (root G t i)≤1;simp)
      (by change G.val.edist (root G t u) (root G t u)≤1;simp)
include hr hR hg ha hf hz hη in
theorem adjacent_kernel (i u:Fin j) (k:Fin d):‖K (nbr G t i k) (root G t u)-(if i=u then -m₀*h₀ else 0)‖≤δ:=by
  by_cases he:i=u
  · subst u;rw [if_pos rfl];exact incident G hd η hη a C r l R hr hR hg hz _ _ (adj G t i k).symm (nbr_tree G t r ha i k)
  · rw [if_neg he,sub_zero];apply distant G hd η hη a C r l R hr hR hg hz
    exact apart G t r hf (.inl i) (.inl u) (fun h=>he (Sum.inl.inj h)) _ _ (SimpleGraph.edist_eq_one_iff_adj.mpr (adj G t i k)).le
      (by change G.val.edist (root G t u) (root G t u)≤1;simp)
include hr hR hg ha hf hz hη in
theorem neighbor_kernel (hr1:1≤r) (i u:Fin j) (k v:Fin d):
    ‖K (nbr G t i k) (nbr G t u v)-(if nbr G t i k=nbr G t u v then m₀ else if i=u then m₀*h₀^2 else 0)‖≤δ:=by
  by_cases h0:nbr G t i k=nbr G t u v
  · rw [if_pos h0,←h0];exact diagonal G hd η hη a C r l R hr hR hg hz _ (nbr_tree G t r ha i k)
  · rw [if_neg h0]
    by_cases he:i=u
    · subst u;rw [if_pos rfl];exact second G hd η hη a C r l R hr hR hg hz _ (root G t i) _ hr1
        (adj G t i k).symm (adj G t i v) h0 (root_tree G t r ha i)
    · rw [if_neg he,sub_zero];apply distant G hd η hη a C r l R hr hR hg hz
      exact apart G t r hf (.inl i) (.inl u) (fun h=>he (Sum.inl.inj h)) _ _ (SimpleGraph.edist_eq_one_iff_adj.mpr (adj G t i k)).le
        (SimpleGraph.edist_eq_one_iff_adj.mpr (adj G t u v).symm).le
#print axioms root_kernel
#print axioms adjacent_kernel
#print axioms neighbor_kernel
end Vu.DefectActualChartLocalSchurData
