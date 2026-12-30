import scripts.DefectActualPhysicalMomentContraction
import scripts.DefectActualWardPoleToTransport
import scripts.DefectActualPairCostEnvelope
/-! Real determinant variance and alternate-phase mixed drift, not
proxy moments. All three costs are explicit finite expectations or
pointwise continuous stochastic-transport majorants already checked. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualLocalStarScale Vu.DefectActualNativeMomentWindow Vu.DefectActualDeletedPairComparison
 Vu.DefectReversiblePhaseStationarity Vu.DefectActualSwitchTransportODE Vu.DefectUniformGraphEndpoint
 Vu.DefectActualSimpleSwitchRatio Vu.DefectActualAlternatePhaseBridge Vu.DefectActualWardPoleToTransport
 Vu.DefectActualWardLeadingRelease Vu.DefectActualContractedSwitchCovariance
namespace Vu.DefectActualTransportVarianceSplice
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def a (η:ℝ)(q:Proposal N d→Prop)(s:Proposal N d):ℝ:=Real.log ‖graphRatio (switchEquiv N d q) graphOf η s‖
def b (η:ℝ)(s:Proposal N d):ℝ:=(oldQ η s).re
def avg (q:Proposal N d→Prop) (η c:ℝ) (h:Proposal N d→ℂ):ℂ:=masked (guard q) (fun s=>F η c (graphOf s)*h s)
theorem transfer (q:Proposal N d→Prop) (η c:ℝ) (f g:Proposal N d→ℂ):
  ‖avg q η c f-avg q η c g‖≤𝔼 s:Proposal N d,if guard q s then ‖f s-g s‖ else 0:=by
  unfold avg masked;rw [←Finset.expect_sub_distrib];apply (RCLike.norm_expect_le (K:=ℝ)).trans
  apply Finset.expect_le_expect;intro s _;by_cases h:guard q s
  · simp only [if_pos h,←mul_sub,norm_mul,F,phase_norm,one_mul,le_refl]
  · simp [h]
theorem finite (R:ℕ) (η γ β c M W:ℝ) (hd:3≤d) (hη:0<η)
  (h:∀ (v:ℝ),v=c ∨ v= -c→∀(b:Bool)(i j k t:Fin 4),i≠j→k≠t→ ‖Vu.DefectActualCovarianceNativeWindow.diff N d R γ β η v hd b i j k t‖≤M)
  (hw:‖weight N d R (spec N d β η hd) (F η c) η-tree N d R (F η c) η‖/η≤W):
  let P:=spec N d β η hd;let q:=admiss R (radius d γ η) P;let C:=(N:ℂ)*avg q η c (fun s=>(a η q s:ℂ)^2)
  let Y:=(N:ℂ)*avg q η c (fun s=>(a η q s:ℂ)*(b η s:ℂ))
  ‖C-8*pole N d R η c‖≤(N:ℝ)*Vu.DefectActualPairCostWindow.avg 0 N d R β γ η hd+64*M+8*(W+1) ∧
  ‖Y+pole N d R η c‖≤(N:ℝ)*Vu.DefectActualPairCostWindow.avg 1 N d R β γ η hd+8*M+(W+1):=by
  intro P q C Y
  let y:=Vu.DefectActualPhysicalMomentContraction.V (N:=N) (d:=d) η
  let z:=Vu.DefectActualPhysicalMomentContraction.B (N:=N) (d:=d) η
  let C':=(N:ℂ)*avg q η c (fun s=>(y s)^2);let Y':=(N:ℂ)*avg q η c (fun s=>y s*z s)
  let p:=pole N d R η c;let t:=θ R P η c
  obtain ⟨h₁,h₂⟩:=Vu.DefectActualContractedSwitchCovariance.point R η γ β c M hd h
  obtain ⟨he₁,he₂⟩:=Vu.DefectActualPhysicalMomentContraction.identities q η c
  change C'=_ at he₁;change Y'=_ at he₂
  have hc₁:‖C'-8*t‖≤64*M:=by rw [he₁];exact h₁
  have hc₂:‖Y'+t‖≤8*M:=by rw [he₂];exact h₂
  have hp:‖t-p‖≤W+1:=Vu.DefectActualWardPoleToTransport.finite R P η c W hd hη hw
  have h₃:‖C-C'‖≤(N:ℝ)*Vu.DefectActualPairCostWindow.avg 0 N d R β γ η hd:=by
    unfold C C';rw [←mul_sub,norm_mul,Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
    apply (transfer q η c _ _).trans;unfold Vu.DefectActualPairCostWindow.avg
    apply Finset.expect_le_expect;intro s _
    change (if guard q s then ‖(a η q s:ℂ)^2-(y s)^2‖ else 0)≤(if guard q s then Vu.DefectActualSwitchPairProductCosts.test 0 η q s else 0)
    by_cases hx:guard q s
    · simp only [if_pos hx]
      change ‖((a η q s:ℂ)^2)-(((_ :ℝ):ℂ)^2)‖≤|_|
      rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs];exact le_rfl
    · simp [hx]
  have h₄:‖Y-Y'‖≤(N:ℝ)*Vu.DefectActualPairCostWindow.avg 1 N d R β γ η hd:=by
    unfold Y Y';rw [←mul_sub,norm_mul,Complex.norm_natCast];apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
    apply (transfer q η c _ _).trans;unfold Vu.DefectActualPairCostWindow.avg
    apply Finset.expect_le_expect;intro s _
    change (if guard q s then ‖(a η q s:ℂ)*(b η s:ℂ)-y s*z s‖ else 0)≤(if guard q s then Vu.DefectActualSwitchPairProductCosts.test 1 η q s else 0)
    by_cases hx:guard q s
    · simp only [if_pos hx]
      change ‖((a η q s:ℂ)*(b η s:ℂ))-(((_ :ℝ):ℂ)*((_ :ℝ):ℂ))‖≤|_|
      rw [←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs];exact le_rfl
    · simp [hx]
  constructor
  · have hsp:‖8*t-8*p‖≤8*(W+1):=by rw [←mul_sub,norm_mul,Complex.norm_ofNat];linarith only [hp]
    have hx:=norm_add_le (C-C') (C'-8*t);have hy:=norm_add_le (C-8*t) (8*t-8*p)
    rw [sub_add_sub_cancel] at hx hy;change ‖C-8*p‖≤_;linarith only [hx,hy,h₃,hc₁,hsp]
  · have hx:=norm_add_le (Y-Y') (Y'+t);have hy:=norm_add_le (Y+t) (p-t)
    rw [show Y-Y'+(Y'+t)=Y+t by ring] at hx;rw [show Y+t+(p-t)=Y+p by ring,norm_sub_rev p t] at hy
    change ‖Y+p‖≤_;linarith only [hx,hy,h₄,hc₂,hp]
#print axioms transfer
#print axioms finite
end Vu.DefectActualTransportVarianceSplice
