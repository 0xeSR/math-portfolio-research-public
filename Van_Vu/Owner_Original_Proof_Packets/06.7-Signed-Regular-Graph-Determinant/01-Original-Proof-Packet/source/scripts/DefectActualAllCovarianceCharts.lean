import scripts.DefectActualChosenCovariance
import scripts.DefectActualAlternateNativeError
/-! All physical covariance labels, not a selected subfamily. A source-wide
entry cap controls the full iid proxy (including rejected proposals).
Two supports have the same transformed bits iff they are the very same
original unordered pair. -/
noncomputable section
open LocalLaw
open scoped BigOperators
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualCrossProductBudget Vu.DefectActualSharpChartLoss Vu.DefectActualThreeCompletions
 Vu.DefectActualDeletedPairComparison Vu.DefectActualLocalStarScale Vu.DefectActualLiteralSourceCaps
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualEdgeResolventMoments Vu.DefectCrossProductStability Vu.DefectActualChartPositions
 Vu.DefectActualChartFullProxy Vu.DefectActualOldOnlyWard Vu.DefectActualChosenCovariance
 Vu.DefectReversiblePhaseStationarity Vu.DefectActualSwitchTransportODE Vu.DefectActualCrossRows
 Vu.DefectKestenMcKayCavityGlue Vu.DefectActualOldMarkedCavity
namespace Vu.DefectActualAllCovarianceCharts
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def idx3 (m:Fin 3) (i:Fin 4):Fin 4:=if m=0 then i else π (m=2) i
set_option maxHeartbeats 2000000 in
theorem bits (i j k t:Fin 4) (h:decide (i<2)≠decide (j<2)) (h':decide (k<2)≠decide (t<2)):
   ((leftBit i j=leftBit k t ∧ rightBit i j=rightBit k t)↔((i=k ∧ j=t)∨(i=t ∧ j=k))):=by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases t <;> first | (exfalso;exact h rfl) | (exfalso;exact h' rfl) | decide
theorem inj (m:Fin 3):Function.Injective (idx3 m):=by
  intro i j hij
  by_cases h:m=0
  · simpa only [idx3,if_pos h] using hij
  · apply pos_inj (m=2);simpa only [idx3,if_neg h] using hij
theorem chart:∀i j k t:Fin 4,i≠j→k≠t→∃m:Fin 3,
    let z:=idx3 m
    decide (z i<2)≠decide (z j<2) ∧ decide (z k<2)≠decide (z t<2) ∧
    ((leftBit (z i) (z j)=leftBit (z k) (z t) ∧ rightBit (z i) (z j)=rightBit (z k) (z t))↔
      ((i=k ∧ j=t)∨(i=t ∧ j=k))):=by
  intro i j k t hij hkt
  obtain ⟨m,hx,hy⟩:=choose_chart i j k t hij hkt
  have hh(a b:Fin 4):decide (idx3 m a<2)≠decide (idx3 m b<2) ↔
      decide ((if m=0 then Equiv.refl (Fin 4) else idx (m=2)) a<2)≠decide ((if m=0 then Equiv.refl (Fin 4) else idx (m=2)) b<2):=by
    by_cases h:m=0
    · simp only [idx3,if_pos h,Equiv.refl_apply]
    · simp only [idx3,if_neg h,π,sameHalf]
  have h1:=(hh i j).mpr hx;have h2:=(hh k t).mpr hy;refine ⟨m,h1,h2,?_⟩
  apply (bits _ _ _ _ h1 h2).trans; simp only [(inj m).eq_iff]
open scoped Classical
theorem cap (s:Proposal N d) (η B:ℝ) (hd:3≤d) (hη:0<η) (_hB:0≤B) (i k:Bool)
   (hb:∀a b:Fin N,‖raw (graphOf s) ((η:ℂ)*Complex.I) a b‖≤B):‖L s η i k‖≤4*B:=by
  have h (a b:Bool):‖weight (g d η) a b‖≤1:=by unfold weight;split <;> first | simp | exact cavity_norm d η hd hη
  unfold L rowTransform;apply (norm_sum_le ..).trans
  calc
    _≤∑_a:Bool,∑_b:Bool,B:=by
      apply Finset.sum_le_sum;intro a _
      apply (norm_sum_le ..).trans;apply Finset.sum_le_sum;intro b _
      rw [norm_mul,norm_mul];apply (mul_le_of_le_one_left (norm_nonneg _) _).trans (hb ..)
      simpa only [one_mul] using mul_le_mul (h i a) (h k b) (norm_nonneg _) zero_le_one
    _=4*B:=by simp only [Fintype.sum_bool];ring
set_option maxHeartbeats 1400000 in
theorem all (η a C γ c B:ℝ) (R l:ℕ) (hN:0<N) (hd:3≤d) (hη:0<η) (hB:0≤B) (hG:Nonempty (Graph N d))
   (sb:Bool) (i j k t:Fin 4) (hij:i≠j) (hkt:k≠t):
  let r:=radius d γ η;let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a C d N l (param d η));let q:=admiss R r P;let F:=fun G:Graph N d=>phase c (centeredX η G)
  let p:=fun s:Proposal N d=>Ω R P (graphOf s)
  r≤l→4*l+1≤R→0≤E→E≤1/32→(error a C d N l (param d η)+finiteReferenceConstant d)/factor d≤B →
  ∃m:Fin 3,let z:=idx3 m
    ((leftBit (z i) (z j)=leftBit (z k) (z t) ∧ rightBit (z i) (z j)=rightBit (z k) (z t))↔((i=k ∧ j=t)∨(i=t ∧ j=k))) ∧
    ‖masked (guard q) (fun s=>F (graphOf s)*physical η sb i j k t s)-masked p (fun s=>F (graphOf s)*proxy η sb (z i) (z j) (z k) (z t) s)‖≤
    (2*(258*E)^2+(4*B)^2)*β₀ R γ η P+(K*E+|c| *(168*E)*(K*E+4))*(8*(B/((N:ℝ)*η))):=by
  intro r P E q F p hr hR hE hs hB₀
  have rawcap(G:Graph N d)(hg:Ω R P G)(x y:Fin N):‖raw G ((η:ℂ)*Complex.I) x y‖≤B:=(literal_global G hd η hη a C l R hR hg.1 hg.2 x y).trans hB₀
  have hSig(G:Graph N d)(hg:Ω R P G):(signal G η).im≤B:=Vu.DefectActualAlternateWardEnergy.signal_bound G η B hN (by omega) (fun v=>rawcap G hg v v)
  have hlin(s:Proposal N d)(hh:p s)(x y u v:Bool):‖lin η sb x y u v s‖≤(4*B)^2:=by
    rw [lin,norm_mul,op_norm,pow_two];exact mul_le_mul (cap s η B hd hη hB x y (rawcap _ hh)) (cap s η B hd hη hB u v (rawcap _ hh)) (norm_nonneg _) (by positivity)
  obtain ⟨m,hx,hy,hl⟩:=chart i j k t hij hkt
  refine ⟨m,hl,?_⟩
  by_cases h:m=0
  · subst m;simp only [idx3,if_pos rfl] at hx hy ⊢
    have hF(G:Graph N d):‖F G‖≤1:=(phase_norm ..).le
    have hcard:(Fintype.card (Vu.DefectActualPairedEntryCap.I 2):ℝ)=4:=by norm_num [Vu.DefectActualPairedEntryCap.I]
    have hw:=guarded η a C γ ((4*B)^2) B R l hN hd hη (sq_nonneg _) hB hG sb (leftBit i j) (rightBit i j) (leftBit k t) (rightBit k t) F hF hr hR hE (by linarith only [hs]) (by rw [hcard];linarith only [hs]) hSig (fun s h=>hlin s h ..)
    simp_rw [read _ η sb i j k t hx hy]
    apply hw.trans
    have hz:0≤β₀ R γ η P:=by
      unfold β₀
      have hb:0≤Vu.DefectActualCommonStarScale.bad N d 1 γ η:=Finset.expect_nonneg (fun _ _=>Finset.expect_nonneg (fun _ _=>by split <;> norm_num))
      have hf:=Vu.DefectActualOrdinaryFluxLimit.flux_nonneg N d R (fun _=>True)
      have hmass:0 ≤ Vu.DefectActualTwoSidedStarBudget.mass (fun G:Graph N d=>Vu.DefectActualBicyclicFlux.good R G ∧ ¬P G):=Finset.expect_nonneg (fun _ _=>by split <;> norm_num)
      positivity
    have hK:0≤K:=by unfold K;positivity
    nlinarith only [mul_nonneg (sq_nonneg (258*E)) hz,mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg c) (by positivity : 0≤168*E)) (by positivity : 0≤K*E+4)) (by positivity : 0≤8*(B/((N:ℝ)*η)))]
  · simp only [idx3,if_neg h] at hx hy ⊢
    exact chosen (m=2) sb η a C γ c ((4*B)^2) B R l hN hd hη (sq_nonneg _) hB hG i j k t hij hkt hx hy hr hR hE hs hSig (fun s h=>hlin s h ..)
#print axioms chart
#print axioms cap
#print axioms all
end Vu.DefectActualAllCovarianceCharts
