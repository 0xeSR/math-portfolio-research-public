import scripts.DefectActualShortPatchReference
import LocalLaw.LeafPaddedLocalization
/-! Close pairs need only a tree around their first endpoint;
sufficiently separated pairs have an *exact zero* short reference even
if their two short balls contain cycles. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualShortPatchReference
namespace Vu.DefectActualPairPatchGeometry
variable {N d : ℕ}
theorem near_acyclic (G : SimpleGraph (Fin N)) (i j : Fin N) (r k : ℕ)
    (hk : G.edist i j≤(k:ℕ∞)) (ht : (graphBall G i (r+k)).IsTree):
    (pairBallGraph G i j r).IsAcyclic:=by
  let f : pairBallGraph G i j r →g graphBall G i (r+k):=
    {toFun:=fun v=>⟨v.val,by
       rcases v.property with h|h
       · exact h.trans (ENat.coe_le_coe.mpr (Nat.le_add_right _ _))
       · have hh := (G.edist_triangle (u:=i) (v:=j) (w:=v.val)).trans (add_le_add hk h)
         simpa only [Nat.cast_add,add_comm] using hh⟩
     map_rel':=fun h=>h}
  have hi : Function.Injective f:=fun a b h=>Subtype.ext (congrArg (fun x : graphBallVertices G i (r+k)=>x.val) h)
  intro x p hp
  exact ht.IsAcyclic (p.map f) (hp.map hi)

theorem far_noreach (G : SimpleGraph (Fin N)) (i j : Fin N) (r : ℕ)
    (h : ((4*r+1:ℕ):ℕ∞)<G.edist i j) :
    ¬(pairBallGraph G i j r).Reachable (pairBallLeft G i j r) (pairBallRight G i j r):=by
  intro hr
  obtain ⟨p,hp⟩:=hr.exists_walk_length_eq_dist
  let f : pairBallGraph G i j r →g G:={toFun:=Subtype.val,map_rel':=fun h=>h}
  have hh:=SimpleGraph.edist_le (p.map f)
  change G.edist i j≤((p.map f).length:ℕ∞) at hh
  rw [SimpleGraph.Walk.length_map,hp] at hh
  exact (not_le_of_gt h) (hh.trans (ENat.coe_le_coe.mpr (pairBall_distance_bound G i j r _ _)))

theorem far_P_zero (g : LocalLaw.RegularGraph N d) (hd : 3≤d) (z : ℂ) (hz : 0<z.im)
    (i j : Fin N) (r : ℕ) (hf : ((4*r+1:ℕ):ℕ∞)<g.graph.edist i j):
    g.P r z (semicircleRoot z) i j=0:=by
  rw [←g.pairModel_P i j r (semicircleRoot z) z]
  exact (g.pairModel i j r).extensionGreen_zero_of_not_reachable hd _ _ hz (semicircleRoot_im_pos hz).le
    _ _ (far_noreach g.graph i j r hf)

theorem far_actual (g : LocalLaw.RegularGraph N d) (hd : 3≤d) (z : ℂ) (hz : 0<z.im)
    (r l R : ℕ) (hr : r≤l) (hR : 4*l+1≤R) (hg : ∀o,graphBallExcess g.graph o R≤1)
    (i j : Fin N) (hf : ((4*r+1:ℕ):ℕ∞)<g.graph.edist i j) (ε : ℝ)
    (he : ‖g.G z i j-g.P l z (semicircleRoot z) i j‖≤ε):
    ‖g.G z i j‖≤ε+referenceRadiusConstant d*physicalTransfer d z^(2*r):=by
  have hh:=g.pairP_reference_radius_comparison hd r l R hr hR
    (fun o=>(hg o).trans (finiteOmega_positive d hd)) z hz i j
  rw [far_P_zero g hd z hz i j r hf,sub_zero] at hh
  have ht:=dist_triangle (g.G z i j) (g.P l z (semicircleRoot z) i j) 0
  simpa [dist_eq_norm] using ht.trans (add_le_add he (by simpa [dist_eq_norm] using hh))

theorem near_actual (g : LocalLaw.RegularGraph N d) (hd : 3≤d) (z : ℂ) (hz : 0<z.im)
    (r l R k : ℕ) (hr : r≤l) (hR : 4*l+1≤R) (hg : ∀o,graphBallExcess g.graph o R≤1)
    (i j : Fin N) (hk : g.graph.edist i j≤(k:ℕ∞)) (ht : (graphBall g.graph i (r+k)).IsTree) (ε : ℝ)
    (he : ‖g.G z i j-g.P l z (semicircleRoot z) i j‖≤ε):
    ‖g.G z i j-model g z r i j‖≤ε+|referenceRadiusConstant d| * ((d:ℝ)-1)⁻¹^r:=
  degree_tail g hd z hz r l R hr hR hg i j (near_acyclic g.graph i j r k hk ht) ε he
#print axioms near_acyclic
#print axioms far_noreach
#print axioms far_actual
#print axioms near_actual
end Vu.DefectActualPairPatchGeometry
