import scripts.DefectActualChartUnclip
import scripts.DefectActualCrossProductBudget
import scripts.DefectActualAlternateWardEnergy
/-! The phase-change cost of any chosen cross chart is sharp Ward energy,
not the much larger deterministic squared sup norm. -/
noncomputable section
open LocalLaw
open scoped Classical BigOperators
open Vu.DefectActualChartPositions Vu.DefectActualThreeCompletions Vu.DefectActualRegularSwitchLaw
 Vu.DefectActualClippedChartGuards Vu.DefectActualWeightedChartTransfer Vu.DefectActualDeletedPairComparison
 Vu.DefectActualCrossProductBudget Vu.DefectActualOldOnlyWard Vu.DefectActualRestrictedTraceTest
 Vu.DefectActualMesoscopicCompression Vu.DefectActualEdgeResolventMoments Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion Vu.DefectActualOrdinaryRejection
 Vu.DefectActualSourceRescaling Vu.DefectCrossProductStability Vu.DefectActualMarkedStarGeometry
namespace Vu.DefectActualSharpChartLoss
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def π (b:Bool) (i:Fin 4):Fin 4:=reverseBit b (idx b i)
theorem transfer (b:Bool) (q:Proposal N d→Prop) (f:Obs N):
     loss b q f=𝔼 s:Proposal N d,if guard q s then ‖dest f b s‖ else 0:=by
  let a:=fun s:Proposal N d=>if active b q s then ‖mid f b s‖ else 0
  have he:(𝔼 s:Proposal N d,a s)=𝔼 s:Proposal N d,a (chart b s):=(Fintype.expect_equiv (chartEquiv b) (fun s=>a (chart b s)) a (fun _=>rfl)).symm
  apply he.trans;apply Finset.expect_congr rfl;intro s _
  have hg:active b q (chart b s)↔guard q s:=by rw [active,chart_inv b]
  by_cases hh:guard q s
  · simp only [a,if_pos hh,if_pos (hg.mpr hh),mid,dest,old_deleted,vertex]
  · simp only [a,if_neg hh,if_neg (fun h=>hh (hg.mp h))]
theorem sphere (η T:ℝ) (R:ℕ) (P:Graph N d→Prop) (hd:0<d) (hη:0<η) (hT:0≤T) (hG:Nonempty (Graph N d))
   (hb:∀G:Graph N d,Ω R P G→(signal G η).im≤T):
     (𝔼 t:Proposal N d,if Ω R P (graphOf t) then S t η else 0)≤8*(T/((N:ℝ)*η)):=by
  letI:=hG
  rw [Vu.DefectActualOrdinaryBoundaryFlux.proposal_real,←Fintype.expect_const (ι:=Graph N d) (8*(T/((N:ℝ)*η)))]
  apply Finset.expect_le_expect;intro G _
  have hg(e f:OrientedEdge G):graphOf ((proposalEquiv N d).symm ⟨G,e,f⟩)=G:=rfl
  by_cases h:Ω R P G
  · simp only [hg,if_pos h]
    change (𝔼 e:OrientedEdge G,𝔼 f:OrientedEdge G,S (mk G (e,f)) η)≤_
    rw [←Vu.DefectActualCompressionEnergy.real_prod (fun s:Pair G=>S (mk G s) η)]
    rw [show (𝔼 s:Pair G,S (mk G s) η)=8*((signal G η).im/((N:ℝ)*η)) from Vu.DefectActualPhysicalCrossEnergy.exact_energy G η hη hd]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hb G h) (by positivity)) (by norm_num)
  · simp only [hg,if_neg h,Finset.expect_const_zero];positivity
theorem clip_norm (T:ℝ) (z:ℂ):‖clip T z‖≤‖z‖:=by unfold clip;split <;> simp
theorem actual (b sb:Bool) (R l r:ℕ) (η a C T:ℝ) (hd:3≤d) (hη:0<η) (hT:0≤T) (hG:Nonempty (Graph N d))
    (i j k t:Fin 4) (hij:decide (π b i<2)≠decide (π b j<2)) (hkt:decide (π b k<2)≠decide (π b t<2)):
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a C d N l (param d η));let q:=admiss R r P
  r≤l→4*l+1≤R→0≤E→E≤1→8*(Fintype.card (Vu.DefectActualPairedEntryCap.I 2):ℝ)*E≤1 →
  (∀G:Graph N d,Ω R P G→(signal G η).im≤T)→
  loss b q (clipTest η (258*E) sb i j k t)≤(Vu.DefectActualCrossProductBudget.K*E+4)*(8*(T/((N:ℝ)*η))):=by
  intro P E q hr hR hE h1 hs hb
  let f:Obs N:=clipTest η (258*E) sb i j k t
  let x:=leftBit (π b i) (π b j);let y:=rightBit (π b i) (π b j)
  let u:=leftBit (π b k) (π b t);let v:=rightBit (π b k) (π b t)
  have hK:0≤Vu.DefectActualCrossProductBudget.K:=by unfold Vu.DefectActualCrossProductBudget.K;positivity
  have HC:0≤Vu.DefectActualCrossProductBudget.K*E+4:=by positivity
  have hw:=sphere η T R P (by omega) hη hT hG hb
  apply le_trans _ (mul_le_mul_of_nonneg_left hw HC)
  rw [transfer,Finset.mul_expect]
  apply Finset.expect_le_expect;intro s _
  by_cases h:guard q s
  · have hΩ:Ω R P (graphOf s):=⟨h.2.1.1,h.2.1.2.1⟩
    simp only [if_pos h,if_pos hΩ]
    have hl:‖L s η x y*op sb (L s η u v)‖≤4*S s η:=by
      rw [norm_mul,op_norm]
      nlinarith only [sq_nonneg (‖L s η x y‖-‖L s η u v‖),linear_cost s η hd hη x y,linear_cost s η hd hη u v]
    have hdiff:=point s hd η a C hη r l R hr hR sb x y u v hE h1 hs h
    have ht:=norm_add_le (D s η x y*op sb (D s η u v)-L s η x y*op sb (L s η u v)) (L s η x y*op sb (L s η u v))
    rw [sub_add_cancel] at ht
    have hprod:‖D s η x y*op sb (D s η u v)‖≤(Vu.DefectActualCrossProductBudget.K*E+4)*S s η:=by linarith only [ht,hdiff,hl]
    apply le_trans _ hprod
    change ‖clip (258*E) (deletedGreen η (deleted s) (site s (π b i)) (site s (π b j)))*op sb (clip (258*E) (deletedGreen η (deleted s) (site s (π b k)) (site s (π b t))))‖≤_
    rw [cross s η _ _ hij,cross s η _ _ hkt,norm_mul,norm_mul,op_norm,op_norm]
    exact mul_le_mul (clip_norm ..) (clip_norm ..) (norm_nonneg _) (norm_nonneg _)
  · simp only [if_neg h];split
    · exact mul_nonneg HC (s_nonneg s η)
    · simp
#print axioms transfer
#print axioms sphere
#print axioms actual
end Vu.DefectActualSharpChartLoss
