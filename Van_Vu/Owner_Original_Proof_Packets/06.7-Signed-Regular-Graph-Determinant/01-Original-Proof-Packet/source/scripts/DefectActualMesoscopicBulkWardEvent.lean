import scripts.DefectActualMesoscopicBulkWard
import scripts.DefectActualHHWScalarCap
import GeneralizedBulk.Graph.UniformFourthRates
/-! Quantitative common-good-event Ward bound for the actual finite
bulk contribution, uniform in microscopic height and all bounded
spectral multipliers. The fourth-moment and L1 covariance estimates
are discharged from the pinned graph source, not stipulated. -/
noncomputable section
open Filter MeasureTheory Set GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical Topology
open GeneralizedBulk.External GeneralizedBulk.External.RegularSpectralData
open GeneralizedBulk.Gaussian GeneralizedBulk.Entropy.ChannelRates GeneralizedBulk.KestenMcKay
open GeneralizedBulk.Analysis Vu.DefectActualMesoscopicBulkWard
namespace Vu.DefectActualMesoscopicBulkWardEvent
variable {d:ℕ}{N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω]
theorem merge(P:Measure Ω)[IsProbabilityMeasure P](A B C:Set Ω):
 P.real ((A∩B)∩C)ᶜ≤P.real Aᶜ+P.real Bᶜ+P.real Cᶜ:=by
 rw [compl_inter,compl_inter];exact (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
set_option maxHeartbeats 1800000 in
theorem actual(D:RegularSpectralData d N Ω)(P:Measure Ω)[IsProbabilityMeasure P]
 (hU:∀n,Measure.map (D.spectralRegularGraph n) P=regularGraphLaw (N n) d)(hd:3≤d):
 ∃gap β χ A T:ℝ,0<gap ∧0<β ∧0<χ ∧0<A ∧0<T ∧∃G:ℕ→Set Ω,(∀n,MeasurableSet (G n)) ∧
 ∀ᶠ n in atTop,P.real (G n)ᶜ≤T*(N n:ℝ)^(-β) ∧∀ω∈G n,∀S:Finset (Fin (N n)),(∀k∈S,|D.eigenvalue n ω k|≤2*gap)→
 ∀η:ℝ,0<η→1≤(N n:ℝ)*η→∀i j:Fin 4,∀b:S→ℂ,(∀k,‖b k‖≤1)→
 let z:=spectralParameter 0 η
 (∫t,‖∑k:S,(b k*w D n ω z k.val)*(D.centeredProposalQuadratic n ω k.val i j t:ℂ)‖^2 ∂uniformOrientedProposals (N n) d)
 ≤2*(D.scalarResolvent n ω z).im/((N n:ℝ)*η)+A*(N n:ℝ)^(-χ):=by
 let HC:=D.provedHYCoarseInput P hU hd
 have hE:(0:ℝ)^2<4*((d:ℝ)-1):=by
   have hh:(3:ℝ)≤d:=by exact_mod_cast hd
   nlinarith only [hh]
 obtain ⟨K,gap,L,hK,_,hg,hbulk,hwin,hL⟩:=exists_compact_bulk_window d 0 hE
 let c:=entropyHeight 2 d HC.rigidity_exponent
 have h:=canonical_entropy_height_bounds d HC.rigidity_exponent HC.rigidity_exponent_pos
 change 0<c ∧ c<channelNoiseExponent (channelTheta 1 d) ∧ c<channelNoiseExponent (channelTheta 2 d) ∧ c<HC.rigidity_exponent ∧ c≤1/16 at h
 let HL:=D.provedHYLocalStarInput P hU hd K c h.1 (by linarith [h.2.2.2.2])
 let r:=proposalCovarianceExponent d HC.rigidity_exponent HL.local_exponent c
 obtain ⟨α,hα,_,hχ⟩:=exists_strict_mesoscopic_exponent d HC.rigidity_exponent HL.local_exponent c HL.local_exponent_pos HL.height_range.1 h.2.2.2.1 (by linarith [HL.height_range.2])
 let HM:=D.provedHYMesoscopicInput P hU hd Set.univ α hα
 obtain ⟨B,hB,h₁⟩:=D.normalized_reciprocal_sum_le_rpow_of_HY HM 0 (Set.mem_univ 0) 1 zero_lt_one L
 let β:=min 1 (min HC.events.exponent (min HL.events.exponent HM.events.exponent))
 have hβ:0<β:=lt_min zero_lt_one (lt_min HC.events.exponent_pos (lt_min HL.events.exponent_pos HM.events.exponent_pos))
 have hb₁:β≤1:=min_le_left _ _;have hb₂:β≤HC.events.exponent:=(min_le_right _ _).trans (min_le_left _ _)
 have hb₃:β≤HL.events.exponent:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
 have hb₄:β≤HM.events.exponent:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
 let D₀:=HC.events.constant+HL.events.constant+1;let T:=2*D₀+HM.events.constant
 let G:=fun n=>D.commonOneTwoEntropyGood P HC.events HL.events n∩HM.events.good n
 have hg₀:0<D₀:=by unfold D₀;linarith only [HC.events.constant_pos,HL.events.constant_pos]
 have hχ':2*α<r:=hχ
 refine ⟨gap,β,r-2*α,B^2,T,hg,hβ,sub_pos.mpr hχ',sq_pos_of_pos hB,by unfold T;linarith only [hg₀,HM.events.constant_pos],G,fun n=>(D.measurableSet_commonOneTwoEntropyGood P HC.events HL.events n).inter (HM.events.measurable_good n),?_⟩
 have hd₀:0<d:=by omega
 filter_upwards [D.commonEntropyGood_failure_explicit hU hd₀ 1 HC.events HL.events β hb₂ hb₃ hb₁,D.commonEntropyGood_failure_explicit hU hd₀ 2 HC.events HL.events β hb₂ hb₃ hb₁,eventually_ge_atTop HM.events.threshold,
   D.HY_common_proposal_covariance_window hd HC K hK hbulk c h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 HL,h₁] with n hA hB' hM hcov hl
 have hn:1≤(N n:ℝ):=by exact_mod_cast D.size_pos n
 constructor
 · have hm:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (HM.events.failure_bound n hM)
   rw [ENNReal.toReal_ofReal (mul_nonneg HM.events.constant_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))] at hm
   have hh:=Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hb₄)
   have hh':P.real (HM.events.good n)ᶜ≤HM.events.constant*(N n:ℝ)^(-β):=hm.trans (mul_le_mul_of_nonneg_left hh HM.events.constant_pos.le)
   apply (merge P _ _ _).trans;unfold T D₀;linarith only [hA,hB',hh']
 · intro ω hω S hS η hη hheight i j b hb z
   have hSK:∀k∈S,D.eigenvalue n ω k∈K:=by intro k hk;apply hwin;have hh:=abs_le.mp (hS k hk);constructor <;> linarith
   have hl':∀k∈S,|D.eigenvalue n ω k-0|≤(2:ℝ)^L:=by intro k hk;rw [sub_zero];exact (hS k hk).trans hL
   have he:=hl ω hω.2 S hl' η hη hheight
   have hs:(∑k:S,‖w D n ω z k.val‖)≤B*(N n:ℝ)^α:=by rw [Finset.sum_coe_sort S (fun k=>‖w D n ω z k‖)];exact he
   have hz:z.im=η:=by simp [z,spectralParameter]
   have hv:=Vu.DefectActualMesoscopicBulkWard.actual D n ω S z (by rw [hz];exact hη.ne') hd₀ i j b hb 2 ((N n:ℝ)^(-r)) (by norm_num) (by positivity) (fun k hk l hl=>hcov ω hω.1 S hSK k hk l hl i j)
   rw [hz] at hv;apply hv.trans;apply add_le_add_left
   have hrem:=covariance_l1_error_le_rpow (N n) (D.size_pos n) α r 1 B ((N n:ℝ)^(-r)) (∑k:S,‖w D n ω z k.val‖) zero_le_one hB.le (by positivity) (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (by simp) hs
   have ha:-(r-2*α)= -r+2*α:=by ring
   simpa only [one_mul,ha] using hrem
#print axioms actual
end Vu.DefectActualMesoscopicBulkWardEvent
