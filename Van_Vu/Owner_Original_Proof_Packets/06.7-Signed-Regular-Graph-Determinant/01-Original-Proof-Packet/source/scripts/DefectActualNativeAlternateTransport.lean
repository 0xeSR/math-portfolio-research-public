import scripts.DefectActualCommonTransportCost
import scripts.DefectActualOldPhaseTransport
/-! Close the physical old-edge drift uniformly: its only surviving term
is +i c times the released pole. Quantitative original-window native
bounds below feed the true mean equation, not only a proxy. -/
noncomputable section
open LocalLaw Filter Set
open scoped Topology BigOperators Classical
open Vu.DefectActualTraceWindowEnvelope Vu.DefectActualAlternateScaledDrift Vu.DefectActualNativeMomentWindow
 Vu.DefectActualLocalStarScale Vu.DefectActualOrdinaryRejection Vu.DefectUniformGraphEndpoint
 Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualNativeVarianceRate
 Vu.DefectActualTraceOriginalCutoff Vu.DefectActualOldPhaseTransport Vu.DefectActualWardPoleToTransport
 Vu.DefectActualRegularSwitchLaw Vu.DefectReversiblePhaseStationarity Vu.DefectActualCommonTransportCost
open Vu.DefectActualNativeTraceWindow Vu.DefectActualClippedChartGuards Vu.DefectActualDeletedPairComparison
namespace Vu.DefectActualNativeAlternateTransport
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem mix_ident {N d:ℕ}(q:Proposal N d→Prop)(η u:ℝ):
 mix q η u=Vu.DefectActualTransportVarianceSplice.avg q η u (fun s=>(Vu.DefectActualTransportVarianceSplice.a η q s:ℂ)*(Vu.DefectActualTransportVarianceSplice.b η s:ℂ)):=by
 unfold mix Vu.DefectActualTransportVarianceSplice.avg masked
 apply Finset.expect_congr rfl;intro s _
 by_cases h:guard q s
 · simp only [if_pos h,Vu.DefectActualTransportVarianceSplice.a,Vu.DefectActualTransportVarianceSplice.b,Vu.DefectActualAlternatePhaseBridge.base,F,Vu.DefectActualAlternatePhaseBridge.qval];ring
 · simp [h]
theorem scalar (x j w a b h k l T δ z C V p:ℝ)
 (hx:0≤x)(hj:0≤j)(hw:0≤w)(ha:0≤a)(hb:0≤b)(hh:0≤h)(hk:0≤k)(hl:0≤l)(ht:0≤T)
 (hδ:0≤δ)(hu:δ≤1) (hA:C≤a*x+b*j) (hV:V≤h*x+64*(k*x+l*j)+8*w) (hp:p≤T*x)
 (hz:z≤C+δ*V+3*δ^2*p)(hV₀:0≤V)(hp₀:0≤p):
 z≤(a+b+h+64*k+64*l+8+3*T)*(x+j+w):=by
 have h₁:=mul_le_of_le_one_left hV₀ hu
 have h₂:=mul_le_of_le_one_left hp₀ (show δ^2≤1 by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hu),hu])
 have he:=dominate x j w (a+h+64*k+3*T) (b+64*l) 8 hx hj hw (by positivity) (by positivity) (by norm_num)
 nlinarith only [hz,h₁,h₂,hA,hV,hp,he]
theorem actual (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β):
 ∃K:ℝ,0≤K ∧∀ᶠ w:ℕ×ℝ in joint,let N:=w.1;let H:=w.2;let lo:=etaLower N 401;let R:=logarithmicRadius (c/4) d N
 Nonempty (Graph N d)→lo≤H→∀η∈Icc lo H,∀u:ℝ,|u|≤1→let q':=admiss R (radius d γ η) (spec N d β η hd)
 ‖(N:ℂ)*old q' η u-(u:ℂ)*Complex.I*pole N d R η u‖≤K*M N d R β γ η:=by
 obtain ⟨a,b,ha,hb,hrow'⟩:=Vu.DefectActualAlternateRealProjection.point d c β γ hd hc hc₁ hβ hβc hγ hγβ
 obtain ⟨h,k,hh,hk,hv'⟩:=Vu.DefectActualTransportVarianceEnvelope.actual d c β γ hd hc hc₁ hβ hβc hγ hγβ
 obtain ⟨T,hT,hp'⟩:=Vu.DefectActualPairCostEnvelope.envelope d c β γ hd hc hc₁ hβ hβc hγ hγβ
 let l:=48*(1+B₀ d);have hRef:0≤finiteReferenceConstant d:=zero_le_one.trans (finiteReferenceConstant_ge_one d hd)
 have hf:=factor_pos d hd;have hB₀:0≤B₀ d:=by unfold B₀;positivity
 have hl:0≤l:=by unfold l;positivity
 refine ⟨a+b+h+64*k+64*l+8+3*T,by positivity,?_⟩
 obtain ⟨pn,hn,ph,hph,hrow⟩:=eventually_prod_iff.mp hrow';obtain ⟨H₀,hH₀,hinc⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hph
 have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
 have hh':Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
 have hlog:Tendsto (fun N:ℕ=>Real.log (N:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 filter_upwards [hn'.eventually hn,hn'.eventually (eventually_ge_atTop 2),hn'.eventually (hlog.eventually_ge_atTop (max 1 (factor d))),
  hh'.eventually_lt_const hH₀,hv' 1 (by norm_num),hp' 1 (by norm_num)] with z hnG hN hL hH hv hp
 intro N H lo R hG hband η hη u hu q'
 have hlo:=Vu.DefectTransportCoefficient.etaLower_pos N 401 (show 1<N by omega);have hpos:=hlo.trans_le hη.1
 obtain ⟨hscale,hX⟩:=eligible N d η hd (by omega) ((le_max_left _ _).trans hL) ((le_max_right _ _).trans hL) hη.1
 have hf':=hrow hnG (hinc ⟨hpos,hη.2.trans_lt hH⟩) hG hscale hX (F η u) (fun G=>(phase_norm _ _).le)
 let A:=a*Q N d β γ η+b*J N d R η
 let B:=Vu.DefectActualTransportVarianceEnvelope.bound N d R β γ h k η
 let p:=(N:ℝ)*Vu.DefectActualPairCostWindow.avg 2 N d R β γ η hd
 have hA:‖(N:ℂ)*new q' η u‖≤A:=by rw [norm_mul,Complex.norm_natCast];exact hf'
 have hV:‖(N:ℂ)*mix q' η u+pole N d R η u‖≤B:=by
   have hm:=((hv hG hband).1 η hη u hu).2
   change ‖(N:ℂ)*(Vu.DefectActualTransportVarianceSplice.avg q' η u (fun s=>(Vu.DefectActualTransportVarianceSplice.a η q' s:ℂ)*(Vu.DefectActualTransportVarianceSplice.b η s:ℂ)))+pole N d R η u‖≤B at hm
   rw [mix_ident];exact hm
 have hv₀:0≤B:=(norm_nonneg _).trans hV
 have hp₀:0≤p:=by
   unfold p Vu.DefectActualPairCostWindow.avg
   apply mul_nonneg (Nat.cast_nonneg _) (Finset.expect_nonneg _)
   intro s _
   split
   · exact mul_nonneg (sq_nonneg _) (abs_nonneg _)
   · exact le_rfl
 have hP:p≤T*Q N d β γ η:=(hp hG hband).1 η hη 2
 have hz:=Vu.DefectActualOldPhaseTransport.finite R η u γ β A B hd hpos hA hV
 obtain ⟨hx,hj,hw⟩:=positive N d R β γ η hd hpos ((by norm_num: (0:ℝ)≤1).trans ((le_max_left _ _).trans hL))
 have hcst:B=h*Q N d β γ η+64*(k*Q N d β γ η+l*J N d R η)+8*W N d R η:=by
   unfold B Vu.DefectActualTransportVarianceEnvelope.bound Vu.DefectActualCovarianceTransportEnvelope.major
   unfold Vu.DefectActualAlternateJetWindow.ledger Q J W l;ring
 exact scalar (Q N d β γ η) (J N d R η) (W N d R η) a b h k l T |u| _ A B p hx hj hw ha hb hh hk hl hT (abs_nonneg _) hu le_rfl hcst.le hP hz hv₀ hp₀
#print axioms scalar
#print axioms actual
end Vu.DefectActualNativeAlternateTransport
