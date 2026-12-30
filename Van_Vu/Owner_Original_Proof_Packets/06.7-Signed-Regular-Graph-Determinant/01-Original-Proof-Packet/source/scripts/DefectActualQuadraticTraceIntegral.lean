import scripts.DefectActualQuadraticTraceTail
import scripts.DefectActualTraceIntegratedMajorant
/-! An actual integrable, absolute nonconjugated trace-square error.
Straight-line Stieltjes resolvent differentiation incurs no inverse-height
logarithm after integration on the admissible polylog/N band. -/
noncomputable section
open LocalLaw Filter Set MeasureTheory
open scoped BigOperators Classical Topology
open Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualHolomorphicTrace
 Vu.DefectActualWeightedCross Vu.DefectActualCovarianceTraces Vu.DefectActualHYEnvelopeLimit
 Vu.DefectActualBicyclicFlux Vu.DefectActualTraceWindowEnvelope Vu.DefectActualTraceIntegratedMajorant
 Vu.DefectActualQuadraticTraceTail Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualQuadraticTraceIntegral
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def A (d N:ℕ) (β:ℝ):ℝ:=2*sourceUniformLawConstant d*band (d+4) N 200 β/factor d
def C (d:ℕ):ℝ:=18/(factor d)^2+2
def stat (N d R:ℕ) (η:ℝ):ℝ:=𝔼 G:Graph N d,if good R G then size G η else 0
def J (N d:ℕ) (c H:ℝ):ℝ:=∫η in (etaLower N 401)..H,stat N d (logarithmicRadius (c/4) d N) η
theorem continuous (N d R:ℕ) (η:ℝ) (hη:0<η):ContinuousAt (stat N d R) η:=by
  unfold stat;simp only [Fintype.expect_eq_sum_div_card];apply ContinuousAt.div_const
  apply tendsto_finset_sum Finset.univ;intro G _
  by_cases hh:good R G
  · simp only [if_pos hh]
    have he:(fun t:ℝ=>‖dm G (Z t)‖)=ᶠ[𝓝 η] size G:=by
      filter_upwards [lt_mem_nhds hη] with t ht;exact (congrArg norm (trace_square G t ht)).symm
    apply ContinuousAt.congr _ he
    apply ContinuousAt.norm
    unfold dm;apply ContinuousAt.div_const;apply tendsto_finset_sum Finset.univ;intro i _
    apply ContinuousAt.pow;apply ContinuousAt.inv₀ (by unfold Z;fun_prop)
    exact Vu.DefectActualSpectralLog.shifted_eigenvalue_nonzero _ η hη
  · simp only [if_neg hh];exact continuousAt_const
theorem integrable (N d R:ℕ) (lo hi:ℝ) (hlo:0<lo) (hh:lo≤hi):IntervalIntegrable (stat N d R) volume lo hi:=
  ContinuousOn.intervalIntegrable_of_Icc hh (fun x hx=>(continuous N d R x (hlo.trans_le hx.1)).continuousWithinAt)
theorem eligible (N d:ℕ) (η:ℝ) (hN:0<N) (hlog:1≤Real.log (N:ℝ)) (hf:2*factor d≤Real.log (N:ℝ)) (hd:3≤d) (hη:etaLower N 401≤η):
  1/(N:ℝ)≤η ∧ Real.log (N:ℝ)^400≤(N:ℝ)*(η/(2*factor d)):=by
  let L:=Real.log (N:ℝ);have hn:0<(N:ℝ):=by exact_mod_cast hN
  have hf₀:=factor_pos d hd
  have hpow:L^400*(2*factor d)≤L^401:=by rw [pow_succ];exact mul_le_mul_of_nonneg_left hf (by dsimp [L];positivity)
  have hh:L^401≤η*(N:ℝ):=(div_le_iff₀ hn).mp hη
  refine ⟨(div_le_iff₀ hn).mpr ((one_le_pow₀ hlog).trans hh),?_⟩
  rw [←mul_div_assoc];apply (le_div_iff₀ (by positivity : 0<2*factor d)).mpr
  exact (hpow.trans hh).trans_eq (mul_comm ..)
theorem actual (d:ℕ) (c β:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32) (ε:ℝ) (hε:0<ε):
  ∀ᶠ w:ℕ×ℝ in joint,Nonempty (Graph w.1 d)→etaLower w.1 401≤w.2→|J w.1 d c w.2|<ε:=by
  have hn':Tendsto Prod.fst joint (atTop:Filter ℕ):=tendsto_fst
  have hη':Tendsto Prod.snd joint (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have hb:=weighted (d+4) 200 1 β hβ (by decide)
  simp only [pow_one] at hb
  have ha:Tendsto (fun N:ℕ=>A d N β*Real.log (N:ℝ)) atTop (𝓝 0):=by
    convert hb.const_mul (2*sourceUniformLawConstant d/factor d) using 1
    · funext N;unfold A;ring
    · simp
  have he:= (ha.comp hn').add (hη'.const_mul (C d))
  simp only [mul_zero,add_zero] at he
  have hl:Tendsto (fun N:ℕ=>Real.log (N:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hn'.eventually (tail d 4 c β hd hc hc₁ hβ hβc),hn'.eventually (eventually_ge_atTop 2),
    hn'.eventually (hl.eventually_ge_atTop (max 1 (2*factor d))),hη'.eventually_le_const zero_lt_one,he.eventually_lt_const hε] with w hw hN hlog h1 hfinal
  intro hg hband
  let N:=w.1;let H:=w.2;let lo:=etaLower N 401;let R:=logarithmicRadius (c/4) d N
  have hn:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hlo:0<lo:=Vu.DefectTransportCoefficient.etaLower_pos N 401 (by omega)
  have hf:=factor_pos d hd
  have hL:1≤Real.log (N:ℝ):=(le_max_left _ _).trans hlog
  have hF:2*factor d≤Real.log (N:ℝ):=(le_max_right _ _).trans hlog
  have hK:0≤sourceUniformLawConstant d:=by linarith only [sourceUniformLawConstant_ge_four d]
  have hA:0≤A d N β:=by unfold A band;positivity
  have hC:0≤C d:=by unfold C;positivity
  have nn(η:ℝ):0≤stat N d R η:=Finset.expect_nonneg (fun _ _=>by unfold size;split <;> positivity)
  have hh:=mono (stat N d R) (A d N β) 0 0 (C d) 1 0 lo H N hlo hband (eligible N d lo (by omega) hL hF hd le_rfl).1 h1 hn hA le_rfl le_rfl hC zero_lt_one zero_lt_one (fun η _=>nn η)
  have hx(η:ℝ)(hy:η∈Icc lo H):stat N d R η≤ major (A d N β) 0 0 (C d) 1 0 η:=by
    have hwin:=eligible N d η (by omega) hL hF hd hy.1
    have hη:0<η:=hlo.trans_le hy.1
    have hQ:=hw hg η hη (hy.2.trans h1) hwin.2
    have hrec:1/η≤(N:ℝ):=by rw [one_div];exact (inv_le_comm₀ hη hn).mpr (by simpa only [one_div] using hwin.1)
    have hn1:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by omega)
    have htail:(1/η)^2*(2/(N:ℝ)^4)≤2:=by
      apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hrec 2) (by positivity : 0≤2/(N:ℝ)^4)).trans
      rw [←mul_div_assoc];apply (div_le_iff₀ (pow_pos hn _)).mpr
      linarith only [pow_le_pow_right₀ hn1 (by decide : 2≤4)]
    apply hQ.trans ((add_le_add_left htail _).trans_eq _)
    unfold major A C scale;simp only [zero_mul,add_zero];ring
  have hJ:J N d c H≤A d N β*Real.log (N:ℝ)+C d*H:=by simpa only [zero_mul,zero_div,add_zero] using hh hx
  have h0:0≤J N d c H:=intervalIntegral.integral_nonneg hband (fun η _=>nn η)
  rw [abs_of_nonneg h0];exact hJ.trans_lt hfinal
#print axioms integrable
#print axioms actual
end Vu.DefectActualQuadraticTraceIntegral
