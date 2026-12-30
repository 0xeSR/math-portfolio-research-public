import scripts.DefectActualAnnealedTraceIntegral
/-! The surviving diagonal conjugated covariance contains Im m_G/eta.
Replacing it by the true Kesten--McKay value is legal even at the
polylogarithmic cutoff: Young's inequality plus the existing physical
trace-square beats the normalizing 1/eta with room to spare. -/
noncomputable section
open Filter Set LocalLaw MeasureTheory
open scoped BigOperators Classical Topology
open Vu.DefectActualEdgeResolventMoments Vu.DefectActualTraceScaledPoint Vu.DefectActualBicyclicFlux
 Vu.DefectActualTreeCavityNormalization Vu.DefectUniformGraphEndpoint Vu.DefectActualTraceWindowEnvelope
namespace Vu.DefectActualWardCenterWindow
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def ledger (N d R:ℕ) (η:ℝ):ℝ:=(N:ℝ)*energy N d R η+(Real.log (N:ℝ)^2)⁻¹*η⁻¹
theorem scalar (n η L a:ℝ) (hn:0<n) (hη:0<η) (hL:0<L) (hv:L^2≤n*η):
   a/η≤n*a^2+(L^2)⁻¹*η⁻¹:=by
  have h₁:(n*η)⁻¹≤(L^2)⁻¹:=inv_anti₀ (sq_pos_of_pos hL) hv
  have hh:(n*η*a-1)^2≥0:=sq_nonneg _
  have h₂:a/η≤n*a^2+(n*η)⁻¹*η⁻¹:=by
    rw [show (n*η)⁻¹*η⁻¹=1/(n*η^2) by field_simp [hn.ne',hη.ne'];ring]
    rw [show a/η=(n*η*a)/(n*η^2) by field_simp [hn.ne',hη.ne'];ring,show n*a^2+1/(n*η^2)=(n*a^2*(n*η^2)+1)/(n*η^2) by field_simp [hn.ne',hη.ne']]
    apply (div_le_div_iff_of_pos_right (by positivity : 0<n*η^2)).mpr;nlinarith only [sq_nonneg (2*(n*η*a)-1)]
  exact h₂.trans (add_le_add_left (mul_le_mul_of_nonneg_right h₁ (inv_nonneg.mpr hη.le)) _)
theorem point (N d R:ℕ) (η:ℝ) (hN:0<N) (hlog:1≤Real.log (N:ℝ)) (hlo:etaLower N 401≤η)
   (hG:Nonempty (Graph N d)) (P:Graph N d→Prop) (F:Graph N d→ℂ) (hF:∀G,‖F G‖≤1):
  ‖𝔼 G:Graph N d,if good R G ∧ P G then F G*(((signal G η).im-(center d η).im:ℝ):ℂ) else 0‖/η≤ledger N d R η:=by
  letI:=hG;let L:=Real.log (N:ℝ);have hn:0<(N:ℝ):=by exact_mod_cast hN
  have hL:0<L:=zero_lt_one.trans_le hlog
  have hv:L^2≤(N:ℝ)*η:=(pow_le_pow_right₀ hlog (by decide : 2≤401)).trans (by simpa only [mul_comm] using (div_le_iff₀ hn).mp hlo)
  have hη:0<η:=by by_contra! he;nlinarith only [hv,sq_pos_of_pos hL,mul_nonpos_of_nonneg_of_nonpos hn.le he]
  rw [div_eq_mul_inv];apply (mul_le_mul_of_nonneg_right (RCLike.norm_expect_le (K:=ℝ)) (inv_nonneg.mpr hη.le)).trans
  unfold ledger energy;rw [Finset.expect_mul,Finset.mul_expect,←Fintype.expect_const (ι:=Graph N d) ((L^2)⁻¹*η⁻¹),←Finset.expect_add_distrib]
  apply Finset.expect_le_expect;intro G _
  by_cases hg:good R G
  · simp only [if_pos hg]
    have hpre:=scalar (N:ℝ) η L ‖signal G η-center d η‖ hn hη hL hv
    by_cases hp:P G
    · simp only [if_pos (And.intro hg hp),norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply le_trans _ hpre
      rw [div_eq_mul_inv];apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hη.le)
      apply (mul_le_of_le_one_left (abs_nonneg _) (hF G)).trans
      exact Complex.abs_im_le_norm (signal G η-center d η)
    · simp only [if_neg (show ¬(good R G ∧ P G) from fun e=>hp e.2),norm_zero,zero_mul];positivity
  · simp only [if_neg hg,if_neg (show ¬(good R G ∧ P G) from fun e=>hg e.1),norm_zero,zero_mul,mul_zero,zero_add];positivity
theorem integrated (d:ℕ) (c β γ:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β) (ε:ℝ) (hε:0<ε):
   ∀ᶠ w:ℕ×ℝ in joint,Nonempty (Graph w.1 d)→etaLower w.1 401≤w.2→
       (∫η in (etaLower w.1 401)..w.2,ledger w.1 d (logarithmicRadius (c/4) d w.1) η)<ε:=by
  have hlog:Tendsto (fun N:ℕ=>Real.log (N:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrec:Tendsto (fun N:ℕ=>(Real.log (N:ℝ))⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hlog
  have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  have hη':Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have he:0<ε/2:=by positivity
  filter_upwards [Vu.DefectActualAnnealedTraceIntegral.actual d c β γ hd hc hc₁ hβ hβc hγ hγβ (ε/2) he,
    hn'.eventually (eventually_ge_atTop 2),hn'.eventually (hlog.eventually_ge_atTop 1),hn'.eventually (hrec.eventually_lt_const he),hη'.eventually_le_const zero_lt_one] with w hw hn hl hs h1
  intro hG hband
  let N:=w.1;let H:=w.2;let R:=logarithmicRadius (c/4) d N;let lo:=etaLower N 401;let L:=Real.log (N:ℝ)
  have hL:0<L:=zero_lt_one.trans_le hl
  have hlow:0<lo:=Vu.DefectTransportCoefficient.etaLower_pos N 401 (by omega)
  have heI:IntervalIntegrable (fun η:ℝ=>(N:ℝ)*energy N d R η) volume lo H:=Vu.DefectActualTracePositiveHeightContinuity.integrable (N:=N) R lo H hd hlow hband
  have hrecI:IntervalIntegrable (fun η:ℝ=>η⁻¹) volume lo H:=(continuousOn_id.inv₀ (fun η (h:η∈Icc lo H)=>(hlow.trans_le h.1).ne')).intervalIntegrable_of_Icc hband
  have hN:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hprod:1≤lo*(N:ℝ):=by dsimp only [lo,etaLower];rw [div_mul_cancel₀ _ hN.ne'];exact one_le_pow₀ hl
  have hLH:H/lo≤(N:ℝ):=(div_le_iff₀ hlow).mpr (h1.trans (by simpa only [mul_comm] using hprod))
  have hlog':Real.log (H/lo)≤L:=Real.log_le_log (div_pos (hlow.trans_le hband) hlow) hLH
  have hsmall:(L^2)⁻¹*Real.log (H/lo)≤L⁻¹:=(mul_le_mul_of_nonneg_left hlog' (by positivity)).trans_eq (by field_simp [hL.ne'];ring)
  change (∫η in lo..H,(N:ℝ)*energy N d R η+(L^2)⁻¹*η⁻¹)<ε
  rw [intervalIntegral.integral_add heI (hrecI.const_mul ((L^2)⁻¹)),intervalIntegral.integral_const_mul ((L^2)⁻¹),Vu.DefectErrorLedger.logarithmic_band lo H hlow (hlow.trans_le hband)]
  have hw':=(le_abs_self _).trans_lt (hw hG hband)
  exact (add_lt_add hw' (hsmall.trans_lt hs)).trans_eq (by ring)
#print axioms scalar
#print axioms point
#print axioms integrated
end Vu.DefectActualWardCenterWindow
