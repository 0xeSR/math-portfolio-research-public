import scripts.DefectActualMesoscopicBoundaryReference
import scripts.DefectActualMesoscopicCutTransfer
import scripts.DefectActualTraceSourceRelease
import scripts.DefectActualGeometryMass
/-! The deterministic upper branch seed is supplied by the actual HY
law at the precise (possibly rounded) mesoscopic height, not assumed
as another rigidity or probabilistic input. -/
noncomputable section
open Filter Set MeasureTheory LocalLaw GeneralizedBulk.Graph
open scoped BigOperators Classical Topology
open Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualMesoscopicBranchRestart
open Vu.DefectActualDiskReference Vu.DefectActualMesoscopicBoundaryReference Vu.DefectActualEdgeResolventMoments
open Vu.DefectActualHYEnvelopeLimit Vu.DefectActualLiteralSourceCaps Vu.DefectActualNativeMomentWindow
open Vu.DefectCanonicalSourceSpectrum Vu.DefectActualBicyclicFlux Vu.DefectActualTwoSidedStarBudget
open Vu.DefectActualMesoscopicCutTransfer Vu.DefectGeometryConditionedBand
namespace Vu.DefectActualMesoscopicUpperSeed
set_option maxHeartbeats 800000 in
theorem actual(d:ℕ)(hd:3≤d)(N:ℕ→ℕ)(hi:Tendsto N atTop atTop)(hn:∀n,0<N n)
 [∀n,Nonempty (GeneralizedBulk.Graph.RegularGraph (N n) d)](η:ℕ→ℝ)
 (hη:Tendsto η atTop (𝓝 0))(hlo:∀ᶠ n in atTop,Vu.DefectUniformGraphEndpoint.etaLower (N n) 401≤η n):
 Tendsto (fun n=>(regularGraphLaw (N n) d).real {g|rad d<‖signal (localGraph g) (η n)-root d‖}) atTop (𝓝 0):=by
 let c:ℝ:=1/2;let β:ℝ:=1/128;let K:=sourceUniformLawConstant d
 have hc:0<c:=by norm_num [c]
 have hc₁:c<1:=by norm_num [c]
 have hβ:0<β:=by norm_num [β]
 have hcβ:β≤c/32:=by norm_num [c,β]
 have hK:0≤K:=by dsimp [K];linarith only [sourceUniformLawConstant_ge_four d]
 have hf:=factor_pos d hd
 have hs:0<rad d:=div_pos (Vu.DefectActualMicroscopicTransfer.densityZero_pos d hd) (by norm_num)
 have hgeo:=(Vu.DefectActualGeometryMass.actual_bad d c hd hc.le hc₁).comp hi
 have hband:=(Vu.DefectActualTraceWindowEnvelope.band_vanish d β hβ).comp hi
 have harr:Tendsto (fun n=>Vu.DefectActualTraceWindowEnvelope.b d (N n) β+6*η n/(factor d)^2) atTop (𝓝 0):=by
   simpa using hband.add ((hη.const_mul 6).div_const ((factor d)^2))
 have hN:Tendsto (fun n=>(N n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hi
 have hrate:Tendsto (fun n=>2/(N n:ℝ)^4) atTop (𝓝 0):=by
   simpa only [div_eq_mul_inv,mul_zero] using ((tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (α:=ℝ) (n:=4) (by decide)).comp hN)).const_mul (2:ℝ))
 have hall:=Vu.DefectActualAtHeightFailure.actual d 4 12 400 c β hd (by norm_num) (by norm_num) hc hc₁ hβ hcβ
 apply squeeze_zero' (Eventually.of_forall (fun _=>measureReal_nonneg)) _ (by simpa only [add_zero,Function.comp_apply] using hgeo.add hrate)
 filter_upwards [hlo,hi.eventually hall,hi.eventually (LocalLaw.eventually_log_ge_nat (max 1 (factor d))),harr.eventually_le_const hs] with n hlo' hall' hℓ he
 let R:=logarithmicRadius (c/4) d (N n);let P:=spec (N n) d β (η n) hd
 let G:=GeneralizedBulk.Graph.RegularGraph (N n) d
 have hx:0<(N n:ℝ):=Nat.cast_pos.mpr (hn n)
 obtain ⟨hl,hX⟩:=Vu.DefectActualTraceOriginalCutoff.eligible (N n) d (η n) hd (hn n) ((le_max_left _ _).trans hℓ) ((le_max_right _ _).trans hℓ) hlo'
 have hη':0<η n:=(one_div_pos.mpr hx).trans_le hl
 have hp:=hall' (inferInstance:Nonempty (GeneralizedBulk.Graph.RegularGraph (N n) d)) (η n) hη' (by rw [show Real.log (N n:ℝ)^(400:ℝ)=Real.log (N n:ℝ)^400 from Real.rpow_natCast _ 400];exact (div_le_iff₀ hx).mpr (by simpa only [mul_comm] using hX))
 have hgood(g:G)(hg:P (localGraph g)):‖signal (localGraph g) (η n)-root d‖≤rad d:=by
   have hz:0<((η n:ℂ)*Complex.I).im:=by simpa using hη'
   have a₀:=literal (localGraph g) ((η n:ℂ)*Complex.I) hd hz 12 K (logarithmicRadius β d (N n)) hg
   rw [←sig (localGraph g) (η n) hη',boundary_eq d hd] at a₀
   have hsa:=source_band d (N n) 200 β (η n) K hd (hn n) hη' hK ((le_max_left _ _).trans hℓ) hX
   apply a₀.trans;apply (add_le_add (div_le_div_of_nonneg_right hsa hf.le) (le_of_eq ?_)).trans he
   simp [norm_mul,Real.norm_eq_abs,abs_of_pos hη']
 let Bad:Set G:={g|rad d<‖signal (localGraph g) (η n)-root d‖}
 have hb: (regularGraphLaw (N n) d).real Bad=(𝔼 g:G,if g∈Bad then (1:ℝ) else 0):=by
   rw [avg];have ee:(fun g:G=>if g∈Bad then (1:ℝ) else 0)=Bad.indicator (fun _=>1):=by funext g;by_cases hg:g∈Bad <;>simp [Set.indicator,hg]
   rw [ee,integral_indicator (Set.to_countable _).measurableSet,setIntegral_const];simp only [smul_eq_mul,mul_one]
 change (regularGraphLaw (N n) d).real Bad≤badFraction (good (N:=N n) (d:=d) R)+2/(N n:ℝ)^4
 rw [hb,Vu.DefectActualGeometryMass.bad_expect]
 apply le_trans _ (add_le_add_left hp _)
 rw [mass,←Finset.expect_add_distrib]
 apply Finset.expect_le_expect;intro g _
 change (if g∈Bad then (1:ℝ) else 0)≤(if ¬good R (localGraph g) then 1 else 0)+(@ite ℝ (good R (localGraph g) ∧ ¬P (localGraph g)) (Classical.propDecidable _) 1 0)
 by_cases hi:g∈Bad
 · have hnot:¬P (localGraph g):=fun H=>not_lt_of_ge (hgood g H) hi
   by_cases hg:good R (localGraph g) <;> simp [hi,hg,hnot]
 · rw [if_neg hi];split_ifs <;> norm_num
#print axioms actual
end Vu.DefectActualMesoscopicUpperSeed
