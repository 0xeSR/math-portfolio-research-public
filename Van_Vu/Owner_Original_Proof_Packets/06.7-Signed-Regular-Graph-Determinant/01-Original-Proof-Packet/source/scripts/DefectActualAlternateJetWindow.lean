import scripts.DefectActualAlternateJetTraceForm
import scripts.DefectActualAnnealedTraceIntegral
import scripts.DefectActualQuadraticTraceIntegral
/-! A continuous, uniform, vanishing-integral envelope for the entire
alternate-phase second jet, even with an arbitrary bounded graph mark
and graph-dependent acceptability clipping. No latent stochastic gate. -/
noncomputable section
open LocalLaw Filter Set MeasureTheory
open scoped BigOperators Classical Topology
open Vu.DefectActualBicyclicFlux Vu.DefectUniformGraphEndpoint Vu.DefectActualEdgeResolventMoments
 Vu.DefectActualTreeCavityNormalization Vu.DefectActualTraceScaledPoint Vu.DefectActualQuadraticTraceTail
 Vu.DefectActualAlternateJetTraceForm Vu.DefectActualTraceWindowEnvelope
namespace Vu.DefectActualAlternateJetWindow
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def ledger (N d R:ℕ) (K η:ℝ):ℝ:=K*(1+(N:ℝ)*energy N d R η+Vu.DefectActualQuadraticTraceIntegral.stat N d R η)
theorem point:∃K:ℝ,0≤K ∧∀N d R:ℕ,∀η:ℝ,0<N→3≤d→0<η→η≤1→∀F:Graph N d→ℂ,(∀G,‖F G‖≤1)→
    (N:ℝ)*‖𝔼 G:Graph N d,if good R G then F G*av G η else 0‖≤ledger N d R K η:=by
  obtain ⟨K,hK,hw⟩:=Vu.DefectActualAlternateJetTraceForm.bound;refine ⟨K,hK,?_⟩
  intro N d R η hN hd hη h1 F hF
  let W:=fun G:Graph N d=>if good R G then (1:ℝ) else 0
  have hmass:(𝔼 G:Graph N d,W G)≤1:=by
    by_cases h:Nonempty (Graph N d)
    · letI:=h;rw [←Fintype.expect_const (ι:=Graph N d) (1:ℝ)]
      apply Finset.expect_le_expect;intro G _;unfold W;split <;> norm_num
    · exact (show (𝔼 G:Graph N d,W G)=0 by haveI:=not_nonempty_iff.mp h;simp).le.trans zero_le_one
  let E:=fun G:Graph N d=>if good R G then ‖signal G η-center d η‖^2 else 0
  let Q:=fun G:Graph N d=>if good R G then size G η else 0
  apply (mul_le_mul_of_nonneg_left (RCLike.norm_expect_le (K:=ℝ)) (Nat.cast_nonneg N)).trans
  rw [Finset.mul_expect]
  have hp(G:Graph N d):(N:ℝ)*‖(if good R G then F G*av G η else 0)‖≤K*(W G+(N:ℝ)*E G+Q G):=by
    by_cases hg:good R G
    · simp only [W,E,Q,if_pos hg,norm_mul]
      apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hF G)) (Nat.cast_nonneg N)).trans
      exact hw N d G η hN hd hη h1
    · simp only [W,E,Q,if_neg hg,norm_zero,mul_zero,zero_add,le_refl]
  apply (Finset.expect_le_expect (s:=Finset.univ) (fun G _=>hp G)).trans
  simp only [←Finset.mul_expect,Finset.expect_add_distrib]
  unfold ledger
  exact mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right hmass _) _) hK
theorem integrated (d:ℕ) (c β γ K:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (hγ:0<γ) (hγβ:γ≤β) (hK:0≤K) (ε:ℝ) (hε:0<ε):
   ∀ᶠ w:ℕ×ℝ in joint,Nonempty (Graph w.1 d)→etaLower w.1 401≤w.2→
      |∫η in (etaLower w.1 401)..w.2,ledger w.1 d (logarithmicRadius (c/4) d w.1) K η|<ε:=by
  let δ:=ε/(3*(K+1));have hδ:0<δ:=by unfold δ;positivity
  have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  have hη':Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
  filter_upwards [Vu.DefectActualAnnealedTraceIntegral.actual d c β γ hd hc hc₁ hβ hβc hγ hγβ δ hδ,
     Vu.DefectActualQuadraticTraceIntegral.actual d c β hd hc hc₁ hβ hβc δ hδ,hn'.eventually (eventually_ge_atTop 2),
     hη'.eventually_lt_const hδ] with w h1 h2 hN hs
  intro hG hband
  let N:=w.1;let H:=w.2;let lo:=etaLower N 401;let R:=logarithmicRadius (c/4) d N
  have hlo:0<lo:=Vu.DefectTransportCoefficient.etaLower_pos N 401 (by omega)
  have he:IntervalIntegrable (fun η:ℝ=>(N:ℝ)*energy N d R η) volume lo H:=Vu.DefectActualTracePositiveHeightContinuity.integrable (N:=N) R lo H hd hlo hband
  have ho:IntervalIntegrable (fun _:ℝ=>(1:ℝ)) volume lo H:=intervalIntegrable_const
  have hq:IntervalIntegrable (Vu.DefectActualQuadraticTraceIntegral.stat N d R) volume lo H:=by
    apply ContinuousOn.intervalIntegrable_of_Icc hband
    intro x hx;exact (Vu.DefectActualQuadraticTraceIntegral.continuous N d R x (hlo.trans_le hx.1)).continuousWithinAt
  have hA:=h1 hG hband;have hB:=h2 hG hband
  have hcst:|(H-lo)*1|<δ:=by rw [mul_one,abs_of_nonneg (sub_nonneg.mpr hband)];linarith only [hs,hlo]
  change |∫η in lo..H,K*(1+(N:ℝ)*energy N d R η+Vu.DefectActualQuadraticTraceIntegral.stat N d R η)|<ε
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (ho.add he) hq,
      intervalIntegral.integral_add ho he,intervalIntegral.integral_const,smul_eq_mul,abs_mul,abs_of_nonneg hK]
  have ha:=abs_add_le ((H-lo)*1) (∫η in lo..H,(N:ℝ)*energy N d R η)
  have hb:=abs_add_le (((H-lo)*1)+(∫η in lo..H,(N:ℝ)*energy N d R η)) (∫η in lo..H,Vu.DefectActualQuadraticTraceIntegral.stat N d R η)
  change |∫η in lo..H,(N:ℝ)*energy N d R η|<δ at hA
  change |∫η in lo..H,Vu.DefectActualQuadraticTraceIntegral.stat N d R η|<δ at hB
  have ht:=add_lt_add (add_lt_add hcst hA) hB
  have hnorm:=hb.trans (add_le_add_right ha _)
  have hsum:K*((δ+δ)+δ)<ε:=by
    have hh:3*(K+1)*δ=ε:=by unfold δ;field_simp
    nlinarith only [hh,hδ]
  exact (mul_le_mul_of_nonneg_left (hnorm.trans ht.le) hK).trans_lt hsum
#print axioms point
#print axioms integrated
end Vu.DefectActualAlternateJetWindow
