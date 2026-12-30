import scripts.DefectActualOldMarkedCavity
/-! Distance-two raw tree reference for two different neighbors of the
same marked root. This is the term that cancels after that root is
physically punctured; adjacency/diagonal estimates alone don't suffice. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualSourceRescaling Vu.DefectKestenMcKayCavityGlue Vu.DefectActualShortPatchReference
  Vu.DefectActualPairPatchGeometry Vu.DefectActualMarkedTreeReference Vu.DefectActualTreeCavityNormalization
namespace Vu.DefectActualTwoHopReference
variable {N d : ℕ}
theorem forest_distance_two {V:Type*} (G : SimpleGraph V) (hg:G.IsAcyclic) {x u y:V}
    (hx:G.Adj x u) (hy:G.Adj u y) (hxy:x≠y):
    G.dist x y=2:=by
  let p:G.Walk x y:=SimpleGraph.Walk.cons hx (SimpleGraph.Walk.cons hy SimpleGraph.Walk.nil)
  have hp:p.IsPath:=by simp [p,SimpleGraph.Walk.isPath_def,hx.ne,hy.ne,hxy]
  obtain ⟨q,hq,hd⟩:=p.reachable.exists_path_of_dist
  have he:=hg.path_unique (⟨p,hp⟩ : G.Path x y) ⟨q,hq⟩
  have hv:=congrArg (fun t:G.Path x y=>t.val.length) he
  change 2=q.length at hv
  omega

theorem normalized_two_hop (G : LocalLaw.RegularGraph N d) (hd : 3≤d) (z : ℂ) (hz : 0<z.im)
    (r l R:ℕ) (hr1 : 1≤r) (hr:r≤l) (hR:4*l+1≤R) (hg:∀o,graphBallExcess G.graph o R≤1)
    (x u y:Fin N) (hx:G.graph.Adj x u) (hy:G.graph.Adj u y) (hxy:x≠y)
    (ht:(graphBall G.graph x (r+2)).IsTree) (ε:ℝ)
    (he:‖G.G z x y-G.P l z (semicircleRoot z) x y‖≤ε):
    ‖G.G z x y-m d z*h d z^2‖≤gap d z r ε:=by
  have hx1:=SimpleGraph.edist_eq_one_iff_adj.mpr hx
  have hy1:=SimpleGraph.edist_eq_one_iff_adj.mpr hy
  have h2:G.graph.edist x y≤(2:ℕ∞):=by simpa [hx1,hy1] using G.graph.edist_triangle (u:=x) (v:=u) (w:=y)
  have hac:=near_acyclic G.graph x y r 2 (by simpa using h2) ht
  let U:pairBallVertices G.graph x y r:=⟨u,Or.inl (by rw [hx1];exact_mod_cast hr1)⟩
  let X:=pairBallLeft G.graph x y r
  let Y:=pairBallRight G.graph x y r
  let P:=pairBallGraph G.graph x y r
  have ha:P.Adj X U:=hx
  have hb:P.Adj U Y:=hy
  have hne:X≠Y:=fun eq=>hxy (congrArg Subtype.val eq)
  have hd2:=forest_distance_two P hac ha hb hne
  have hrch:P.Reachable X Y:=ha.reachable.trans hb.reachable
  have hmodel:model G z r x y=m d z*h d z^2:=by
    unfold model forestKernelColumn
    rw [if_pos hrch,hd2];unfold m h;ring
  have hh:=raw_reference_gap G hd z hz r l R hr hR (fun o=>(hg o).trans (finiteOmega_positive d hd))
    x y hac ε he
  simpa only [hmodel,gap] using hh
#print axioms forest_distance_two
#print axioms normalized_two_hop
end Vu.DefectActualTwoHopReference
