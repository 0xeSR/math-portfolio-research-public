import scripts.DefectActualSingleEdgeWard
/-! Project the two-edge involution back to a single uniform graph
edge *without conditioning its other edge on being acceptable*. The
only additional loss is the actual finite mass of capped rejected
proposals; it appears linearly, not under a square root. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualOldOnlyWard Vu.DefectActualSingleEdgeWard Vu.DefectActualOldCapWardBound
  Vu.DefectActualPairedCompletion Vu.DefectActualPairedEntryCap Vu.DefectActualDeletedWardGain
  Vu.DefectActualFourTerminalFactor Vu.DefectActualDeletedPairComparison Vu.DefectActualRegularSwitchLaw
  Vu.DefectUniformGraphEndpoint Vu.DefectActualSimpleSwitchRatio Vu.DefectActualWeightedCross
  Vu.DefectActualEdgeResolventMoments Vu.DefectActualOrdinaryBoundaryFlux
namespace Vu.DefectActualCappedEdgeMoment
variable {N d : ℕ}
def firstEdge (s : Proposal N d):OrientedEdge (graphOf s):= ((proposalEquiv N d) s).2.1
def edgeSite {g : RegularGraph N d} (e : OrientedEdge g) (i : I 1):Fin N:=if i.2 then e.2.val else e.1
def ownClose (g : RegularGraph N d) (e : OrientedEdge g) (η : ℝ) (m h : ℂ):Prop:=
  ∀i j,‖(shifted g η)⁻¹ (edgeSite e i) (edgeSite e j)-K₀ m h i j‖≤1/16
def cavity (g : RegularGraph N d) (e : OrientedEdge g) (η : ℝ):ℂ:=
  (shifted g η-bond (edgeSite e))⁻¹ e.1 e.2.val
theorem own_cavity_bound (g : RegularGraph N d) (e : OrientedEdge g) (η : ℝ) (hη : 0<η)
    (m h : ℂ) (hm : ‖m‖≤1) (hh : ‖h‖≤1) (ht : h*(1+m*h)=m) (he : ownClose g e η m h):
    ‖cavity g e η‖≤32:=by
  simpa only [cavity,edgeSite,ite_false,if_true,Bool.false_eq_true] using
    actual_cut_cap g (edgeSite e) η hη m h (by decide) hh hm ht he (0,false) (0,true)
theorem proposal_cavity (s : Proposal N d) (η : ℝ) :
    D₁ s η 0 1 = cavity (graphOf s) (firstEdge s) η:=by
  simp only [D₁,P,blk_entry,pos,if_true,if_neg (by decide : (1:Fin 2)≠0)]
  rfl
theorem average_first (hN : 0<N) (hd : 0<d)
    (F : (g:RegularGraph N d)→OrientedEdge g→ℝ):
    (𝔼 s : Proposal N d,F (graphOf s) (firstEdge s))=𝔼 g,𝔼 e,F g e:=by
  rw [proposal_real]
  apply Finset.expect_congr rfl
  intro g _
  have he : 0<Fintype.card (OrientedEdge g):=by rw [orientedEdge_card];positivity
  letI : Nonempty (OrientedEdge g):=Fintype.card_pos_iff.mp he
  change (𝔼 e : OrientedEdge g,𝔼 _:OrientedEdge g,F g e)=_
  simp only [Fintype.expect_const]
theorem actual_capped_second (η : ℝ) (hη : 0<η) (hN : 0<N) (hd : 0<d)
    (m h : ℂ) (hm : ‖m‖≤1) (hh : ‖h‖≤1) (ht : h*(1+m*h)=m)
    (q : Proposal N d→Prop) (p : RegularGraph N d→Prop)
    (cap : (g:RegularGraph N d)→OrientedEdge g→Prop)
    (hC : ∀g e,cap g e → ownClose g e η m h)
    (hp : ∀s,guard q s → p (graphOf s)) (ho : ∀s,guard q s → oldClose s η m h):
    (𝔼 g:RegularGraph N d,𝔼 e:OrientedEdge g,if cap g e then ‖cavity g e η‖^2 else 0)≤
      64*(33:ℝ)^4*(𝔼 g:RegularGraph N d,if p g then (signal g η).im/((N:ℝ)*η) else 0)+
       1024*(𝔼 s:Proposal N d,if cap (graphOf s) (firstEdge s) ∧ ¬guard q s then (1:ℝ) else 0):=by
  let f:=fun s:Proposal N d=>if guard q s then ‖D₁ s η 0 1‖^2 else 0
  let b:=fun s:Proposal N d=>if cap (graphOf s) (firstEdge s) ∧ ¬guard q s then (1:ℝ) else 0
  have hrow (s : Proposal N d):
      (if cap (graphOf s) (firstEdge s) then ‖cavity (graphOf s) (firstEdge s) η‖^2 else 0)≤f s+1024*b s:=by
    by_cases hc:cap (graphOf s) (firstEdge s)
    · by_cases hg:guard q s
      · simp [f,b,hc,hg,proposal_cavity]
      · simp only [f,b,hc,hg,not_false_eq_true,and_true,if_true,if_false,zero_add,mul_one]
        exact (pow_le_pow_left₀ (norm_nonneg _) (own_cavity_bound _ _ η hη m h hm hh ht (hC _ _ hc)) 2).trans_eq (by norm_num)
    · simp only [f,b,hc,false_and,if_false,mul_zero,add_zero];split <;> positivity
  rw [←average_first hN hd (fun g e=>if cap g e then ‖cavity g e η‖^2 else 0)]
  refine (Finset.expect_le_expect (fun s _=>hrow s)).trans ?_
  rw [Finset.expect_add_distrib,←Finset.mul_expect]
  exact add_le_add_right (actual_single_guarded_ward η hη hd m h hm hh ht q p hp ho) _
#print axioms own_cavity_bound
#print axioms average_first
#print axioms actual_capped_second
end Vu.DefectActualCappedEdgeMoment
