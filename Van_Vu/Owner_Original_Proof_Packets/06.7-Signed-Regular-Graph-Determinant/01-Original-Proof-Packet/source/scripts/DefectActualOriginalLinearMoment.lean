import scripts.DefectActualTransformedCovariance
import scripts.DefectActualEdgeWard
import scripts.DefectActualCoordinateWardLift
/-! Squared physical leading term on arbitrary full original root
orders and iid remote coordinates. Equality is on the *uncut* uniform
law for each fixed graph, before imposing any good event. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualTransformedCovariance Vu.DefectActualEdgeWard Vu.DefectActualConditionalSwitchDrift
  Vu.DefectActualEdgeResolventMoments Vu.DefectActualRegularSwitchLaw Vu.DefectActualWeightedCross
  Vu.DefectActualCoordinateWardLift Vu.DefectActualRemoteProfileMoment Vu.DefectActualStarSurgery
namespace Vu.DefectActualOriginalLinearMoment
variable {N d n j:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem iid (G:Graph N d) (η t:ℝ) (hη:0<η) (hd:0<d) (i k:Bool):
   (𝔼 e:OrientedEdge G,𝔼 f:OrientedEdge G,‖transformed G η t i k e f‖^2)=
      (1+t^2)^2*((signal G η).im/((N:ℝ)*η)):=by
  have hc:=actual_transformed_covariance G η t hη hd i i k k
  have hw:=actual_cross_ward G hd η hη i k
  have hw':(𝔼 e:OrientedEdge G,𝔼 f:OrientedEdge G,‖C G η i k e f‖^2)=(signal G η).im/((N:ℝ)*η):=by
    simpa only [Complex.normSq_eq_norm_sq] using hw
  rw [←hw']
  apply Complex.ofReal_injective
  simpa only [Fintype.expect_eq_sum_div_card,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq] using hc
theorem chart (G:Graph N d) (E:Fin n≃Fin j×Fin d) (η t:ℝ) (hη:0<η) (hN:0<N) (hd:0<d) (i k:Fin n) (hik:i≠k):
    (𝔼 x:Coordinates G j,‖transformed G η t true true (x.2.2 (E i).1 (E i).2) (x.2.2 (E k).1 (E k).2)‖^2)=
      (1+t^2)^2*((signal G η).im/((N:ℝ)*η)):=by
  let F:=fun e f:OrientedEdge G=>‖transformed G η t true true e f‖^2
  haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  let v:Fin N:=⟨0,hN⟩
  haveI:Nonempty (RootOrder G j):=⟨⟨fun _=>v,fun _=>Fintype.equivOfCardEq (by rw [Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree,G.property.degree_eq])⟩⟩
  let H:=fun (_:RootOrder G j) (e:sample G n)=>F (e i) (e k)
  change (𝔼 x:Coordinates G j,H ((split G E x).1) ((split G E x).2))=_
  rw [actual_law];dsimp only [H]
  rw [Vu.DefectActualAnchorSeparation.pair_expect i k (Ne.symm hik) F,Fintype.expect_const]
  exact iid G η t hη hd true true
#print axioms iid
#print axioms chart
end Vu.DefectActualOriginalLinearMoment
