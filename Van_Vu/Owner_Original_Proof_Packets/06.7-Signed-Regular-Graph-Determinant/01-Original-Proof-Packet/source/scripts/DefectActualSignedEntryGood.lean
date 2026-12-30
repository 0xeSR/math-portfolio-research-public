import scripts.DefectActualSignedSwitchCap
import scripts.DefectActualNativeTraceWindow
/-! Uniform all-entry bound at the genuine log^401/N cutoff, with an actual
vanishing exceptional graph fraction. No implicit switch conditioning. -/
noncomputable section
open Filter LocalLaw
open scoped BigOperators Classical Topology
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSignedSwitchCap Vu.DefectActualTwoSidedStarBudget
open Vu.DefectActualBicyclicFlux Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization
open Vu.DefectActualHYEnvelopeLimit Vu.DefectActualLiteralSourceCaps Vu.DefectActualMesoscopicCompression
open Vu.DefectGeometryConditionedBand
namespace Vu.DefectActualSignedEntryGood
set_option maxHeartbeats 1000000
def B(d:ℕ):ℝ:=Vu.DefectActualNativeTraceWindow.B₀ d
theorem pos(d:ℕ)(hd:3≤d):1≤B d:=by
 unfold B Vu.DefectActualNativeTraceWindow.B₀
 have h₁:=finiteReferenceConstant_ge_one d hd;have h₂:=factor_pos d hd
 linarith only [div_nonneg (zero_le_one.trans h₁) h₂.le]
theorem actual(d:ℕ)(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)
 [∀n,Nonempty (Graph (N n) d)](η:ℕ→ℝ)(hlo:∀ᶠ n in atTop,Vu.DefectUniformGraphEndpoint.etaLower (N n) 401≤η n):
 Tendsto (fun n=>mass (fun G:Graph (N n) d=>¬safe G (η n) (B d))) atTop (𝓝 0):=by
 let c:ℝ:=1/2;let β:ℝ:=1/128;let K:=sourceUniformLawConstant d
 have hc:0<c:=by norm_num[c]
 have hc₁:c<1:=by norm_num[c]
 have hb:0<β:=by norm_num[β]
 have hbc:β≤c/32:=by norm_num[β,c]
 have hK:0≤K:=by dsimp[K];linarith only [sourceUniformLawConstant_ge_four d]
 have hf:=factor_pos d hd
 have hgeo:=(Vu.DefectActualGeometryMass.actual_bad d c hd hc.le hc₁).comp hi
 have hband:=(Vu.DefectActualTraceWindowEnvelope.band_vanish d β hb).comp hi
 have hN:Tendsto (fun n=>(N n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hi
 have hrate:Tendsto (fun n=>2/(N n:ℝ)) atTop (𝓝 0):=by simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp hN).const_mul (2:ℝ)
 have hs:=Vu.DefectActualAtHeightFailure.actual d 1 12 400 c β hd (by norm_num) (by norm_num) hc hc₁ hb hbc
 apply squeeze_zero' (Eventually.of_forall (fun _=>Finset.expect_nonneg (fun _ _=>by split <;> norm_num))) _ (by simpa only [add_zero,Function.comp_apply] using hgeo.add hrate)
 filter_upwards [hlo,hi.eventually hs,hi.eventually (LocalLaw.eventually_log_ge_nat (max 1 (factor d))),hband.eventually_le_const zero_lt_one,hi.eventually (Vu.DefectActualHYRadiusWindow.eventual_margin d β c hd hb hbc)] with n hl hhs hL hB hR
 let l:=logarithmicRadius β d (N n);let R:=logarithmicRadius (c/4) d (N n)
 let P:=fun G:Graph (N n) d=>RealSourceLocalLawAt (by omega) 12 l K (param d (η n)) (G:LocalLaw.RegularGraph _ _)
 have hx:0<(N n:ℝ):=Nat.cast_pos.mpr (hn n)
 obtain ⟨hlow,hX⟩:=Vu.DefectActualTraceOriginalCutoff.eligible (N n) d (η n) hd (hn n) ((le_max_left _ _).trans hL) ((le_max_right _ _).trans hL) hl
 have hη:0<η n:=(one_div_pos.mpr hx).trans_le hlow
 have hm:mass (fun G:Graph (N n) d=>good R G ∧ ¬P G)≤2/(N n:ℝ):=by
   simpa only [pow_one] using hhs (inferInstance:Nonempty (Graph (N n) d)) (η n) hη (by rw [show (400:ℝ)=(400:ℕ) by norm_num,Real.rpow_natCast];exact (div_le_iff₀ hx).mpr (by simpa only [mul_comm] using hX))
 have hon(G:Graph (N n) d)(hg:good R G)(hp:P G):safe G (η n) (B d):=by
   intro i j
   have hcap:=literal_global G hd (η n) hη 12 K l R hR hg hp i j
   have he:=source_band d (N n) 200 β (η n) K hd (hn n) hη hK ((le_max_left _ _).trans hL) hX
   apply hcap.trans;rw [add_div];unfold B Vu.DefectActualNativeTraceWindow.B₀
   exact add_le_add_right ((div_le_div_of_nonneg_right he hf.le).trans hB) _
 change mass _≤badFraction (good (N:=N n) (d:=d) R)+2/(N n:ℝ)
 apply le_trans _ (add_le_add_left hm _)
 rw [Vu.DefectActualGeometryMass.bad_expect,mass,mass,←Finset.expect_add_distrib]
 apply Finset.expect_le_expect;intro G _
 by_cases hg:good R G <;> by_cases hs:P G
 · simp [hg,hs,hon G hg hs]
 · split_ifs <;> simp_all
 · split_ifs <;> simp_all
 · split_ifs <;> simp_all
#print axioms actual
end Vu.DefectActualSignedEntryGood
