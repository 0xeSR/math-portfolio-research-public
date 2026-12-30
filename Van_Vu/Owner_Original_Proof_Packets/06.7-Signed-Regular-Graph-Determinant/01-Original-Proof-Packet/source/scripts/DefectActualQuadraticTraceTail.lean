import scripts.DefectActualAtHeightFailure
import scripts.DefectActualDiskTraceCovariance
import scripts.DefectActualTraceOriginalCutoff
/-! Remove the all-frequency HY event without losing the Cauchy gain.
The normalized differentiated raw trace is globally at most eta^{-2}.
Thus overwhelmingly rare bad graphs cost only 2/(N^D eta^2). -/
noncomputable section
open LocalLaw Filter Matrix Metric Set
open scoped BigOperators Classical Topology
open Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization Vu.DefectActualHolomorphicTrace
 Vu.DefectActualWeightedCross Vu.DefectActualConditionalSwitchDrift Vu.DefectActualCovarianceTraces
 Vu.DefectActualDiskReference Vu.DefectActualHYEnvelopeLimit Vu.DefectActualLiteralSourceCaps
 Vu.DefectActualBicyclicFlux Vu.DefectActualSourceHYCap Vu.DefectActualEdgeResolventMoments
 Vu.DefectActualTraceWindowEnvelope
namespace Vu.DefectActualQuadraticTraceTail
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def size (G:Graph N d) (η:ℝ):ℝ:=‖(resolvent G η*resolvent G η).trace/(N:ℂ)‖
theorem global (G:Graph N d) (hN:0<N) (η:ℝ) (hη:0<η):size G η≤(1/η)^2:=by
  haveI:Nonempty (Fin N):=⟨⟨0,hN⟩⟩
  unfold size;rw [trace_square G η hη]
  let v:=Vu.DefectActualSpectralLog.actualEigenvalue G
  let f:=fun i:Fin N=>(((v i:ℂ)-Z η)⁻¹)^2
  have he:dm G (Z η)=𝔼 i:Fin N,f i:=by rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin];rfl
  rw [he];apply (RCLike.norm_expect_le (K:=ℝ)).trans
  rw [←Fintype.expect_const (ι:=Fin N) ((1/η)^2)]
  apply Finset.expect_le_expect;intro i _
  have hm:=Complex.abs_im_le_norm ((v i:ℂ)-Z η)
  have hi:(Z η).im=η:=by simp [Z,Complex.mul_im]
  rw [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,hi,abs_of_pos hη] at hm
  simp only [f,norm_pow,norm_inv,one_div]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) ((inv_le_inv₀ (hη.trans_le hm) hη).mpr hm) 2
def P (N d:ℕ) (β:ℝ) (hd:3≤d) (G:Graph N d):Prop:=
   ∀w:ℂ,0<w.im→Real.log (N:ℝ)^(400:ℝ)/(N:ℝ)≤w.im→
   RealSourceLocalLawAt (by omega) 12 (logarithmicRadius β d N) (sourceUniformLawConstant d) w (G:LocalLaw.RegularGraph N d)
def scale (N d:ℕ) (β η:ℝ):ℝ:=2*sourceUniformLawConstant d*band (d+4) N 200 β/(factor d*η)+18/(factor d)^2
theorem cutoff {A:Type*} [Fintype A] [Nonempty A] (p q:A→Prop) (f:A→ℝ) (M B:ℝ)
    (hM:0≤M) (hglob:∀i,f i≤B) (hpoint:∀i,q i→f i≤M):
   (𝔼 i:A,if p i then f i else 0)≤M+B*Vu.DefectActualTwoSidedStarBudget.mass (fun i=>p i ∧ ¬q i):=by
  unfold Vu.DefectActualTwoSidedStarBudget.mass
  rw [Finset.mul_expect,←Fintype.expect_const (ι:=A) M,←Finset.expect_add_distrib]
  apply Finset.expect_le_expect;intro i _
  by_cases hp:p i
  · by_cases hq:q i
    · simpa [hp,hq] using hpoint i hq
    · simpa [hp,hq] using (hglob i).trans (le_add_of_nonneg_left hM)
  · simpa [hp] using hM
theorem source (d D:ℕ) (c β:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32):
   ∀ᶠ N:ℕ in atTop,Nonempty (Graph N d)→
       Vu.DefectActualTwoSidedStarBudget.mass (fun G:Graph N d=>good (logarithmicRadius (c/4) d N) G ∧ ¬P N d β hd G)≤2/(N:ℝ)^D:=by
  filter_upwards [actual_HY_geometry d D 12 400 c β hd (by norm_num) (by norm_num) hc hc₁ hβ hβc] with N hN
  intro hGraph
  rw [Vu.DefectActualAtHeightFailure.exact_mass]
  exact hN hGraph
theorem row (G:Graph N d) (η β:ℝ) (hd:3≤d) (hN:1≤N) (hη:0<η) (h1:η≤1)
    (hL:1≤Real.log (N:ℝ)) (hX:Real.log (N:ℝ)^400≤(N:ℝ)*(η/(2*factor d))) (hp:P N d β hd G):
    size G η≤scale N d β η:=by
  have hC:0≤sourceUniformLawConstant d:=by linarith only [sourceUniformLawConstant_ge_four d]
  apply Vu.DefectActualDiskTraceCovariance.actual G η β _ hd hN hC hη h1 hL hX
  intro w hw hx
  apply hp w hw
  exact (show Real.log (N:ℝ)^(400:ℝ)/(N:ℝ)=Real.log (N:ℝ)^400/(N:ℝ) from
      congrArg (fun z:ℝ=>z/(N:ℝ)) (Real.rpow_natCast (Real.log (N:ℝ)) 400)).le.trans hx
theorem tail (d D:ℕ) (c β:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32):
   ∀ᶠ N:ℕ in atTop,Nonempty (Graph N d)→∀η:ℝ,0<η→η≤1→Real.log (N:ℝ)^400≤(N:ℝ)*(η/(2*factor d))→
    (𝔼 G:Graph N d,if good (logarithmicRadius (c/4) d N) G then size G η else 0)
        ≤scale N d β η+(1/η)^2*(2/(N:ℝ)^D):=by
  filter_upwards [source d D c β hd hc hc₁ hβ hβc,eventually_ge_atTop 1,LocalLaw.eventually_log_ge_nat 1] with N hG hN hlog
  intro hne η hη h₁ hX
  letI:=hne
  let R:=logarithmicRadius (c/4) d N;let Q:=P N d β hd
  have hK:0≤sourceUniformLawConstant d:=by linarith only [sourceUniformLawConstant_ge_four d]
  have hF:0<factor d:=factor_pos d hd
  have hL:0≤Real.log (N:ℝ):=by change 1≤Real.log (N:ℝ) at hlog;linarith
  have hz:0≤scale N d β η:=by unfold scale band;positivity
  apply (cutoff (good R) Q (fun G=>size G η) _ _ hz (fun G=>global G (by omega) η hη)
      (fun G=>row G η β hd hN hη h₁ hlog hX)).trans
  exact add_le_add_left (mul_le_mul_of_nonneg_left (hG hne) (sq_nonneg _)) _
#print axioms global
#print axioms cutoff
#print axioms source
#print axioms row
#print axioms tail
end Vu.DefectActualQuadraticTraceTail
