import scripts.DefectActualChartFullProxy
/-! A single, explicitly chosen completion transports any physical pair of
off-diagonal deleted entries to the true full iid linear kernel. The
phase switch, chart rejection and nonlinear error are all charged. -/
noncomputable section
open LocalLaw
open scoped Classical BigOperators
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualCrossProductBudget Vu.DefectActualSharpChartLoss Vu.DefectActualThreeCompletions
 Vu.DefectActualDeletedPairComparison Vu.DefectActualLocalStarScale Vu.DefectActualLiteralSourceCaps
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualEdgeResolventMoments Vu.DefectCrossProductStability Vu.DefectActualChartPositions
 Vu.DefectActualWeightedChartTransfer Vu.DefectActualChartFullProxy Vu.DefectActualOldOnlyWard
 Vu.DefectReversiblePhaseStationarity Vu.DefectActualSwitchTransportODE
namespace Vu.DefectActualChosenCovariance
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def physical (η:ℝ) (sb:Bool) (i j k t:Fin 4) (s:Proposal N d):ℂ:=
 deletedGreen η (deleted s) (site s i) (site s j)*op sb (deletedGreen η (deleted s) (site s k) (site s t))
def proxy (η:ℝ) (sb:Bool) (i j k t:Fin 4):Proposal N d→ℂ:=lin η sb (leftBit i j) (rightBit i j) (leftBit k t) (rightBit k t)
theorem pos_inj (b:Bool):Function.Injective (π b):=(reverseBit b).injective.comp (idx b).injective
theorem read (s:Proposal N d) (η:ℝ) (sb:Bool) (i j k t:Fin 4) (h₁:decide (i<2)≠decide (j<2)) (h₂:decide (k<2)≠decide (t<2)):
    physical η sb i j k t s=phys η sb (leftBit i j) (rightBit i j) (leftBit k t) (rightBit k t) s:=by
  unfold physical;rw [cross s η _ _ h₁,cross s η _ _ h₂];rfl
set_option maxHeartbeats 1200000 in
theorem chosen (b sb:Bool) (η a C γ c M T:ℝ) (R l:ℕ) (hN:0<N) (hd:3≤d) (hη:0<η) (hM:0≤M) (hT:0≤T) (hG:Nonempty (Graph N d))
   (i j k t:Fin 4) (hij:i≠j) (hkt:k≠t) (hx:decide (π b i<2)≠decide (π b j<2)) (hy:decide (π b k<2)≠decide (π b t<2)):
  let r:=radius d γ η;let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a C d N l (param d η));let q:=admiss R r P;let F:=fun G:Graph N d=>phase c (centeredX η G)
  let p:=fun s:Proposal N d=>Ω R P (graphOf s);let v:=proxy η sb (π b i) (π b j) (π b k) (π b t)
  r≤l→4*l+1≤R→0≤E→E≤1/32→(∀G:Graph N d,Ω R P G→(signal G η).im≤T)→(∀s:Proposal N d,p s→‖v s‖≤M)→
  ‖masked (guard q) (fun s=>F (graphOf s)*physical η sb i j k t s)-masked p (fun s=>F (graphOf s)*v s)‖≤
    (2*(258*E)^2+M)*β₀ R γ η P+(K*E+|c| *(168*E)*(K*E+4))*(8*(T/((N:ℝ)*η))):=by
  intro r P E q F p v hr hR hE hs hb hm
  let f:Obs N:=clipTest η (258*E) sb i j k t
  let aa:=masked (guard q) (fun s=>F (graphOf s)*physical η sb i j k t s)
  let bb:=masked p (fun s=>F (graphOf s)*orig f s)
  let cc:=masked (guard q) (fun s=>F (graphOf s)*dest f b s)
  let dd:=masked p (fun s=>F (graphOf s)*v s)
  have hsmall:E≤1/16:=by linarith only [hs]
  have h1:E≤1:=by linarith only [hs]
  have hcard:(Fintype.card (Vu.DefectActualPairedEntryCap.I 2):ℝ)=4:=by norm_num [Vu.DefectActualPairedEntryCap.I]
  have h32:8*(Fintype.card (Vu.DefectActualPairedEntryCap.I 2):ℝ)*E≤1:=by rw [hcard];linarith only [hs]
  have hF:∀G:Graph N d,‖F G‖=1:=fun G=>phase_norm .. 
  have hole:=Vu.DefectActualClippedChartGuards.actual false R γ η ((258*E)^2) hN (by omega) P (fun s=>F (graphOf s)*orig f s) (sq_nonneg _) (fun s _=>by rw [norm_mul,hF,one_mul];exact test_cap η _ sb i j k t (by positivity) _ _)
  have h₀:‖aa-bb‖≤(258*E)^2*β₀ R γ η P:=by
    rw [norm_sub_rev];apply le_trans _ hole;apply le_of_eq;congr 2
    unfold aa masked;apply Finset.expect_congr rfl;intro s _
    change (if guard q s then F (graphOf s)*physical η sb i j k t s else 0)=(if guard q s then F (graphOf s)*orig f s else 0)
    by_cases h:guard q s
    · simp only [if_pos h];rw [show orig f s=physical η sb i j k t s from Vu.DefectActualChartUnclip.actual s hd η a C hη r l R hr hR sb i j k t hij hkt hE hsmall h]
    · simp only [if_neg h]
  have hT₁:=characteristic b sb R l γ η a C c hN hd hη i j k t hr hR hE h1
  have hl:=Vu.DefectActualSharpChartLoss.actual b sb R l r η a C T hd hη hT hG i j k t hx hy hr hR hE h1 h32 hb
  have h₁:‖bb-cc‖≤(258*E)^2*β₀ R γ η P+(|c| *(168*E))*((K*E+4)*(8*(T/((N:ℝ)*η)))):=
    hT₁.trans (add_le_add_left (mul_le_mul_of_nonneg_left hl (by positivity)) _)
  let u:Proposal N d→ℂ:=phys η sb (leftBit (π b i) (π b j)) (rightBit (π b i) (π b j)) (leftBit (π b k) (π b t)) (rightBit (π b k) (π b t))
  have hw:=guarded η a C γ M T R l hN hd hη hM hT hG sb (leftBit (π b i) (π b j)) (rightBit (π b i) (π b j)) (leftBit (π b k) (π b t)) (rightBit (π b k) (π b t)) F (fun G=>(hF G).le) hr hR hE h1 h32 hb hm
  have hc:cc=masked (guard q) (fun s=>F (graphOf s)*u s):=by
    unfold cc masked;apply Finset.expect_congr rfl;intro s _;by_cases h:guard q s
    · simp only [if_pos h];congr 1
      apply Eq.trans (Vu.DefectActualChartUnclip.actual s hd η a C hη r l R hr hR sb (π b i) (π b j) (π b k) (π b t) (fun z=>hij (pos_inj b z)) (fun z=>hkt (pos_inj b z)) hE hsmall h)
      exact read s η sb _ _ _ _ hx hy
    · simp only [if_neg h]
  have h₂:‖cc-dd‖≤K*E*(8*(T/((N:ℝ)*η)))+M*β₀ R γ η P:=by rw [hc];exact hw
  have hA:=dist_triangle aa bb cc;have hB:=dist_triangle aa cc dd;simp only [dist_eq_norm] at hA hB
  change ‖aa-dd‖≤_;linarith only [hA,hB,h₀,h₁,h₂]
#print axioms chosen
end Vu.DefectActualChosenCovariance
