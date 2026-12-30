import scripts.DefectActualTwoHopReference
/-! The two actual old neighbors of a common root only need a radius
r+1 tree at their *root*. This corrects the one-extra-radius risk from
requiring an r+2 tree at their offset endpoint. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualSourceRescaling Vu.DefectKestenMcKayCavityGlue Vu.DefectActualShortPatchReference
  Vu.DefectActualPairPatchGeometry Vu.DefectActualMarkedTreeReference Vu.DefectActualTreeCavityNormalization
namespace Vu.DefectActualCenteredTwoHop
variable {N d:ℕ}
theorem middle_tree (G:SimpleGraph (Fin N)) (x u y:Fin N) (r:ℕ)
    (hx:G.Adj x u) (hy:G.Adj u y) (ht:(graphBall G u (r+1)).IsTree):(pairBallGraph G x y r).IsAcyclic:=by
  let f : pairBallGraph G x y r →g graphBall G u (r+1):=
    {toFun:=fun v=>⟨v.val,by
       rcases v.property with h|h
       · have bound:=(G.edist_triangle (u:=u) (v:=x) (w:=v.val)).trans (add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hx.symm).le h)
         simpa only [Nat.cast_add,Nat.cast_one,add_comm] using bound
       · have bound:=(G.edist_triangle (u:=u) (v:=y) (w:=v.val)).trans (add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hy).le h)
         simpa only [Nat.cast_add,Nat.cast_one,add_comm] using bound⟩
     map_rel':=fun h=>h}
  have hi:Function.Injective f:=fun a b he=>Subtype.ext (congrArg (fun v:graphBallVertices G u (r+1)=>v.val) he)
  intro a p hp;exact ht.IsAcyclic (p.map f) (hp.map hi)
theorem centered_two_hop (G : LocalLaw.RegularGraph N d) (hd : 3≤d) (z : ℂ) (hz : 0<z.im)
    (r l R:ℕ) (hr1 : 1≤r) (hr:r≤l) (hR:4*l+1≤R) (hg:∀o,graphBallExcess G.graph o R≤1)
    (x u y:Fin N) (hx:G.graph.Adj x u) (hy:G.graph.Adj u y) (hxy:x≠y)
    (ht:(graphBall G.graph u (r+1)).IsTree) (ε:ℝ)
    (he:‖G.G z x y-G.P l z (semicircleRoot z) x y‖≤ε):
    ‖G.G z x y-m d z*h d z^2‖≤gap d z r ε:=by
  have hx1:=SimpleGraph.edist_eq_one_iff_adj.mpr hx
  have hac:=middle_tree G.graph x u y r hx hy ht
  let U:pairBallVertices G.graph x y r:=⟨u,Or.inl (by rw [hx1];exact_mod_cast hr1)⟩
  let X:=pairBallLeft G.graph x y r
  let Y:=pairBallRight G.graph x y r
  let P:=pairBallGraph G.graph x y r
  have ha:P.Adj X U:=hx
  have hb:P.Adj U Y:=hy
  have hne:X≠Y:=fun eq=>hxy (congrArg Subtype.val eq)
  have hd2:=Vu.DefectActualTwoHopReference.forest_distance_two P hac ha hb hne
  have hrch:P.Reachable X Y:=ha.reachable.trans hb.reachable
  have hmodel:model G z r x y=m d z*h d z^2:=by
    unfold model forestKernelColumn
    rw [if_pos hrch,hd2];unfold m h;ring
  have hh:=raw_reference_gap G hd z hz r l R hr hR (fun o=>(hg o).trans (finiteOmega_positive d hd))
    x y hac ε he
  simpa only [hmodel,gap] using hh

#print axioms middle_tree
#print axioms centered_two_hop
end Vu.DefectActualCenteredTwoHop
