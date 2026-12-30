import scripts.DefectActualCompactFixedRate
import scripts.DefectActualNativeTraceRate
import scripts.DefectActualHYRadiusWindow
/-! The finitely many deterministic smallness conditions in the actual trace
test hold on a single, degree-dependent neighborhood of zero. -/
noncomputable section
open LocalLaw Filter
open scoped Classical Topology
open Vu.DefectActualTreeCavityNormalization Vu.DefectActualUniformStarScales Vu.DefectActualFirstRootAverage
 Vu.DefectActualPairedEntryCap Vu.DefectActualTraceRootCoercivity Vu.DefectKestenMcKayCavityGlue
 Vu.DefectTransportCoefficient Vu.DefectActualSharpTraceLedger
namespace Vu.DefectActualCompactFixedScores
def u (d:ℕ) (H:ℝ):ℝ:=Vu.DefectUniformGraphEndpoint.cavityU d H
def c (d:ℕ):ℝ:=Fintype.card (I d)
def A (d:ℕ) (H:ℝ):ℝ:=Lmul 1 (H+(d:ℝ))
def T (d:ℕ) (H:ℝ):ℝ:=Kmul d*A d H
def F (d:ℕ):ℝ:=Vu.DefectActualNativeNBInverse.factor d
def scores (d:ℕ) (H t:ℝ):Prop:=
  t≤1/16 ∧ (H+(d:ℝ))*t≤1/2 ∧ A d H*t≤1/16 ∧ (8*c d*A d H)*t≤1 ∧ T d H*t≤1 ∧
  (c d*T d H)*t≤1/8 ∧ 32*t≤u d H ∧ (512*F d*(d:ℝ)^2)*t≤1/2
theorem height (d:ℕ) (η H:ℝ) (hd:3≤d) (hη:0<η) (hH:η≤H):u d H≤‖g d η‖:=by
  rw [g,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cavityU_pos d η hd hη.le)]
  unfold u Vu.DefectUniformGraphEndpoint.cavityU
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact add_le_add hH (Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ hη.le hH 2) _))
theorem small (d:ℕ) (H:ℝ) (hd:3≤d) (hH:0≤H):∀ᶠ t:ℝ in 𝓝 0,scores d H t:=by
  have hh (a b:ℝ) (hb:0<b):∀ᶠ t:ℝ in 𝓝 0,a*t≤b:=by
    have ht:Tendsto (fun t:ℝ=>a*t) (𝓝 0) (𝓝 0):=by simpa using (show ContinuousAt (fun t:ℝ=>a*t) 0 by fun_prop).tendsto
    exact ht.eventually_le_const hb
  filter_upwards [hh 1 (1/16) (by norm_num),hh (H+(d:ℝ)) (1/2) (by norm_num),hh (A d H) (1/16) (by norm_num),
    hh (8*c d*A d H) 1 zero_lt_one,hh (T d H) 1 zero_lt_one,hh (c d*T d H) (1/8) (by norm_num),
    hh 32 (u d H) (cavityU_pos d H hd hH),hh (512*F d*(d:ℝ)^2) (1/2) (by norm_num)] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨by simpa using h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
theorem conditions (d:ℕ) (η H E t:ℝ) (hd:3≤d) (hη:0<η) (h1:η≤H)
  (hE:0≤E) (htE:E≤t) (hs:scores d H t):
  let m:=center d η;let L:=loss_j 1 m E;let κ:=kappa d L;let δ:=16*E
  L≤1 ∧ κ≤1 ∧ E≤1 ∧ ((1:ℕ):ℝ)*(‖m⁻¹‖*E)≤1/2 ∧ 0≤L ∧ 8*c d*L≤1 ∧ 0≤κ ∧ c d*κ≤1/8 ∧
  max E L≤1/16 ∧ δ≤1 ∧ 2*δ≤‖g d η‖ ∧ F d*(2*δ^2)*(d:ℝ)^2≤1/2:=by
  intro m L κ δ
  have hu:=height d η H hd hη h1
  have hH:0≤H:=hη.le.trans h1
  rcases hs with ⟨t₁,t₂,t₃,t₄,t₅,t₆,t₇,t₈⟩
  have hA:0≤A d H:=by unfold A Lmul;positivity
  have hT:0≤Kmul d:=by unfold Kmul;positivity
  have hc:0≤c d:=Nat.cast_nonneg _
  have hF:0≤F d:=by unfold F Vu.DefectActualNativeNBInverse.factor;positivity
  have hL:0≤L:=by dsimp only [L];rw [root_exact];unfold Lmul;positivity
  have hw:L≤A d H*t:=(root_uniform d 1 η H E hd hη h1 hE).trans (mul_le_mul_of_nonneg_left htE hA)
  have hL1:L≤1:=(hw.trans t₃).trans (by norm_num)
  have hκ:0≤κ:=by dsimp only [κ,kappa,Vu.DefectActualInsertionBlock.cap];positivity
  have hκ':κ≤T d H*t:=(insertion d L hL hL1).trans ((mul_le_mul_of_nonneg_left hw hT).trans_eq (by unfold T;ring))
  have hE₁:E≤1:=by linarith only [htE,t₁]
  have hsq:E^2≤t:=by nlinarith only [mul_nonneg hE (sub_nonneg.mpr hE₁),htE]
  have hbb:=mul_le_mul_of_nonneg_left hsq (by positivity : 0≤512*F d*(d:ℝ)^2)
  refine ⟨hL1,hκ'.trans t₅,hE₁,?_,hL,?_,hκ,?_,max_le (htE.trans t₁) (hw.trans t₃),?_,?_,?_⟩
  · simp only [Nat.cast_one,one_mul]
    exact (mul_le_mul (tree_inv d η H hd hη h1) htE hE (by positivity)).trans t₂
  · nlinarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0≤8*c d),t₄]
  · nlinarith only [mul_le_mul_of_nonneg_left hκ' hc,t₆]
  · dsimp only [δ];linarith only [htE,t₁]
  · dsimp only [δ];linarith only [htE,t₇,hu]
  · dsimp only [δ];nlinarith only [hbb,t₈]
#print axioms height
#print axioms small
#print axioms conditions
end Vu.DefectActualCompactFixedScores
