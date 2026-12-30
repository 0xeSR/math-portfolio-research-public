import scripts.DefectActualOrdinaryHYGeometry
import scripts.DefectActualCommonStarIntegral
/-! Uniform actual two-edge old/final tail geometry is dominated by the
already integrated common-star local loss. Two tail vertices are truly
iid before restriction; their two heads need not be independent. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualOrdinaryHYGeometry Vu.DefectActualStarSurgery Vu.DefectActualStarWitness
  Vu.DefectActualAnchorSeparation Vu.DefectActualCommonStarGeometry Vu.DefectActualCommonStarScale
  Vu.DefectActualLocalStarScale Vu.DefectActualEdgeWard Vu.DefectActualRegularSwitchLaw
  Vu.DefectActualOrdinaryBoundaryFlux Vu.DefectOrientedCovariance Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualOrdinaryTailBudget
variable {N d:ℕ}
def fail (g:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (r:ℕ) (u v:Fin N):ℝ:=if pairOK g.val r u v then 0 else 1
theorem single (g:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (r:ℕ) (hN:0<N) (hd:0<d):
    (𝔼 x:Fin N,𝔼 y:Fin N,fail g r x y)≤
      𝔼 t:Coordinates g 1,if avoids g (nonTreeCenters g.val (r+2)) t ∧ far g t (4*r+5) then (0:ℝ) else 1:=by
  let i:Vu.DefectActualAnchorSeparation.I d 1:=.inl 0
  let k:Vu.DefectActualAnchorSeparation.I d 1:=.inr (0,⟨0,hd⟩)
  have hk:k≠i:=by simp [i,k]
  haveI:Nonempty (Fin N):=⟨⟨0,hN⟩⟩
  have h1:=actual_anchors_iid g 1 hd (fun v=>fail g r (v i) (v k))
  have h2:=pair_expect i k hk (fail g r)
  rw [←h2,←h1]
  apply Finset.expect_le_expect;intro t _
  by_cases h:avoids g (nonTreeCenters g.val (r+2)) t ∧ far g t (4*r+5)
  · have ha:(graphBall g.val (anchor g t i) (r+2)).IsTree:=by
      have hh:=h.1.1 0;simpa [i,anchor,vertexEquiv,eqv,nonTreeCenters] using hh
    have hb:(graphBall g.val (anchor g t k) (r+2)).IsTree:=by
      have hh:=h.1.2 0 ⟨0,hd⟩;simpa [k,anchor,vertexEquiv,eqv,nonTreeCenters] using hh
    have hc:((4*r+5:ℕ):ℕ∞)<g.val.edist (anchor g t i) (anchor g t k):=by
      apply lt_of_not_ge;intro hnear;exact h.2 i k ⟨hk,hnear⟩
    simp [fail,h,show pairOK g.val r (anchor g t i) (anchor g t k) from ⟨ha,hb,hc⟩]
  · simp only [if_neg h,fail];split <;> norm_num
theorem actual_ordinary (N d:ℕ) (γ η:ℝ) (hN:0<N) (hd:0<d):
    (𝔼 s:Proposal N d,fail (graphOf s) (radius d γ η) (a s) (c s))≤bad N d 1 γ η:=by
  rw [proposal_real];unfold bad;apply Finset.expect_le_expect;intro g _
  let F:=fail g (radius d γ η)
  have he:=iid_endpoints_real g hd F false false
  change (𝔼 x:OrientedEdge g,𝔼 y:OrientedEdge g,F x.1 y.1)=_ at he
  have hsum: (∑x,∑y,F x y)/(N:ℝ)/(N:ℝ)=𝔼 x:Fin N,𝔼 y:Fin N,F x y:=by
    simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Finset.sum_div]
  exact (he.trans hsum).le.trans (single g _ hN hd)
#print axioms single
#print axioms actual_ordinary
end Vu.DefectActualOrdinaryTailBudget
