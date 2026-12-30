import scripts.DefectActualFirstDriftTransport
import scripts.DefectActualConditionedErrorIdentities
import scripts.DefectActualScaledResidualBound
/-! The literal differentiated graph characteristic, with no stochastic
premise. All guard changes and normalization losses cancel or are
bounded uniformly before integrating the genuine physical residual. -/
noncomputable section
open Filter LocalLaw MeasureTheory Set
open scoped Topology BigOperators Classical
open Vu.DefectActualTraceWindowEnvelope Vu.DefectActualAlternateScaledDrift Vu.DefectActualNativeMomentWindow
 Vu.DefectActualLocalStarScale Vu.DefectActualOrdinaryRejection Vu.DefectUniformGraphEndpoint
 Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualNativeVarianceRate
 Vu.DefectActualTraceOriginalCutoff Vu.DefectActualWardPoleToTransport Vu.DefectActualClippedChartGuards
 Vu.DefectActualRegularSwitchLaw Vu.DefectReversiblePhaseStationarity Vu.DefectActualCommonTransportCost
 Vu.DefectActualBicyclicFlux Vu.DefectActualNativeTraceWindow Vu.DefectActualSwitchTransportODE
 Vu.DefectActualConditionedPhysicalMoment Vu.DefectGeometryConditionedBand Vu.DefectActualUniversalResidual
namespace Vu.DefectActualPhysicalTransportResidual
set_option maxHeartbeats 1800000
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem actual (d:ℕ) (c β γ u:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
 ∃K:ℝ,0≤K ∧∀ᶠ z:ℕ×ℝ in joint,let N:=z.1;let H:=z.2;let lo:=etaLower N 401;let R:=logarithmicRadius (c/4) d N
 Nonempty (Graph N d)→lo≤H→∀η∈Icc lo H,‖physical (good (N:=N) (d:=d) R) u η‖≤K*M N d R β γ η:=by
 obtain ⟨A,hA,ha⟩:=Vu.DefectActualFirstDriftTransport.actual d c β γ hd hc hc₁ hβ hβc hγ hγβ
 obtain ⟨b,e,hb,he,hv⟩:=Vu.DefectActualTransportVarianceEnvelope.actual d c β γ hd hc hc₁ hβ hβc hγ hγβ
 obtain ⟨C,hC,hc'⟩:=Vu.DefectActualCubicTransportEnvelope.envelope d c β γ hd hc hc₁ hβ hβc hγ hγβ
 have hB₀:0≤B₀ d:=(Vu.DefectActualFullTraceDriftEnvelope.constants d hd).1
 let l:=48*(1+B₀ d);have hl:0≤l:=by unfold l;positivity
 let B:=b+64*e+64*l+8;have hB:0≤B:=by unfold B;positivity
 let k:=Vu.DefectActualTraceWindowScores.k d;have hk:0<k:=Vu.DefectActualTraceWindowScores.k_pos d hd
 refine ⟨4*(A+B+4*C)/k,by positivity,?_⟩
 have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
 have hh':Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
 obtain ⟨δ,hδ,hδ'⟩:=Metric.mem_nhds_iff.mp (Vu.DefectActualTraceWindowScores.height d hd)
 filter_upwards [ha,hv 1 (by norm_num),hc' 1 (by norm_num),hn'.eventually (eventually_ge_atTop 2),
   hn'.eventually (Vu.DefectActualGeometryMass.half d c hd hc.le hc₁),
   hn'.eventually (Vu.DefectActualScaledResidualBound.eventually_small_frequency u),hh'.eventually_lt_const hδ] with z h₁ h₂ h₃ hN hmass hu hH
 intro N H lo R hG hband η hη
 have hn:1<N:=by omega
 have hpos:0<η:=(Vu.DefectTransportCoefficient.etaLower_pos N 401 hn).trans_le hη.1
 have hκ:k≤Vu.DefectUniformGraphTransportLedger.kappa d η:=(hδ' (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hpos];exact hη.2.trans_lt hH)).1
 let p:Graph N d→Prop:=good R;let P:=spec N d β η hd;let r:=radius d γ η;let q':=admiss R r P;let t:=phaseScale N u;let T:=M N d R β γ η
 have hτ:|t|≤1:=hu
 have hf:1/2≤‖fraction p‖:=hmass hG
 have hlog:0≤Real.log (N:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
 obtain ⟨hX,hY,hZ⟩:=positive N d R β γ η hd hpos hlog
 have hXT:Q N d β γ η≤T:=by unfold T M;linarith only [hY,hZ]
 obtain ⟨hve,hde⟩:=Vu.DefectActualConditionedErrorIdentities.actual R r P η u (by omega) (by omega) hpos
 have hdr:‖(N:ℂ)*fraction p*driftError p q' u η‖≤A*T:=(congrArg norm hde).le.trans (h₁ hG hband η hη t hτ)
 have hvr:‖(N:ℂ)*fraction p*varianceError p q' u η‖≤B*T:=by
   apply (congrArg norm hve).le.trans;apply (((h₂ hG hband).1 η hη t hτ).1).trans
   have hh:=dominate (Q N d β γ η) (J N d R η) (W N d R η) (b+64*e) (64*l) 8 hX hY hZ (by positivity) (by positivity) (by norm_num)
   simp only [Vu.DefectActualTransportVarianceEnvelope.bound,Vu.DefectActualCovarianceTransportEnvelope.major,Vu.DefectActualAlternateJetWindow.ledger,B,T,M,Q,J,W,l] at hh ⊢
   linarith only [hh]
 let Y:=𝔼 s:GoodProposal p,|increment (goodSwitchEquiv p q') (fun w=>centeredX η (graphOf w.val)) s|^3
 let U:=Vu.DefectActualCubicMomentWindow.avg true N d R β γ η hd
 have hy:0≤Y:=Finset.expect_nonneg (fun _ _=>by positivity)
 have hU:0≤U:=by
   unfold U Vu.DefectActualCubicMomentWindow.avg;apply Finset.expect_nonneg;intro s _
   split
   · exact pow_nonneg (abs_nonneg _) 3
   · exact le_rfl
 have hu₃:U=‖fraction p‖*Y:=by
   have hhh:=congrArg norm (Vu.DefectActualConditionedErrorIdentities.cubic (N:=N) (d:=d) R β γ η hd (Nat.zero_lt_one.trans hn) hpos)
   change ‖(U:ℂ)‖=‖fraction p*(Y:ℂ)‖ at hhh
   simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hU,abs_of_nonneg hy] using hhh
 have hcr:(N:ℝ)*‖fraction p‖*Y≤C*T:=by
   rw [mul_assoc,←hu₃];exact ((h₃ hG hband).1 η hη true).trans (mul_le_mul_of_nonneg_left hXT hC)
 apply Vu.DefectActualScaledResidualBound.actual p q' η u k A B C T hn hd hpos hk hκ hτ hf _ _ hcr
 · simpa only [norm_mul,Complex.norm_natCast] using hdr
 · simpa only [norm_mul,Complex.norm_natCast] using hvr
theorem integral (d:ℕ) (c β γ u:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β) (ε:ℝ)(hε:0<ε):
 ∀ᶠ z:ℕ×ℝ in joint,let N:=z.1;let H:=z.2;let lo:=etaLower N 401;let R:=logarithmicRadius (c/4) d N
 Nonempty (Graph N d)→lo≤H→(∫η in lo..H,‖physical (good (N:=N) (d:=d) R) u η‖)<ε:=by
 obtain ⟨K,hK,hp⟩:=actual d c β γ u hd hc hc₁ hβ hβc hγ hγβ
 let a:=ε/(K+1);have ha:0<a:=by unfold a;positivity
 have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
 filter_upwards [hp,Vu.DefectActualCommonTransportCost.integral d c β γ hd hc hc₁ hβ hβc hγ hγβ a ha,hn'.eventually (eventually_ge_atTop 2)] with z hw hi hn
 intro N H lo R hG hband;have hlo:=Vu.DefectTransportCoefficient.etaLower_pos N 401 (by omega)
 have hr:=(Vu.DefectActualUniversalResidual.continuousOn (good (N:=N) (d:=d) R) u lo H (by omega) hd hlo).norm.intervalIntegrable_of_Icc (μ:=volume) hband
 have hm:=Vu.DefectActualCommonTransportCost.integrable N d R β γ lo H hd hlo hband
 apply (intervalIntegral.integral_mono_on hband hr (hm.const_mul K) (hw hG hband)).trans_lt
 rw [intervalIntegral.integral_const_mul];have hh:=mul_le_mul_of_nonneg_left (hi hG hband).le hK
 have he:K*a<ε:=by unfold a;rw [←mul_div_assoc,div_lt_iff₀ (by positivity:0<K+1)];linarith
 exact hh.trans_lt he
#print axioms actual
#print axioms integral
end Vu.DefectActualPhysicalTransportResidual
