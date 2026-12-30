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
namespace Vu.DefectActualTraceWindowScores
def u (d:ℕ):ℝ:=Vu.DefectUniformGraphEndpoint.cavityU d 0/2
def k (d:ℕ):ℝ:=Vu.DefectUniformGraphTransportLedger.kappa d 0/2
def c (d:ℕ):ℝ:=Fintype.card (I d)
def A (d:ℕ):ℝ:=Lmul 1 (1+(d:ℝ))
def T (d:ℕ):ℝ:=Kmul d*A d
def F (d:ℕ):ℝ:=Vu.DefectActualNativeNBInverse.factor d
def scores (d:ℕ) (t:ℝ):Prop:=
  t≤1/16 ∧ (1+(d:ℝ))*t≤1/2 ∧ A d*t≤1/16 ∧ (8*c d*A d)*t≤1 ∧ T d*t≤1 ∧
  (c d*T d)*t≤1/8 ∧ 32*t≤u d ∧ (512*F d*(d:ℝ)^2)*t≤1/2 ∧ 960*t≤1/2 ∧ 8*t≤k d/2
theorem k_pos (d:ℕ) (hd:3≤d):0<k d:=half_pos (kappa_pos d 0 hd le_rfl)
theorem u_pos (d:ℕ) (hd:3≤d):0<u d:=half_pos (cavityU_pos d 0 hd le_rfl)
theorem height (d:ℕ) (hd:3≤d):∀ᶠ η:ℝ in 𝓝 0, k d≤Vu.DefectUniformGraphTransportLedger.kappa d η ∧ u d≤‖g d η‖:=by
  have hk: k d<Vu.DefectUniformGraphTransportLedger.kappa d 0:=half_lt_self (kappa_pos d 0 hd le_rfl)
  have hu: u d<Vu.DefectUniformGraphEndpoint.cavityU d 0:=half_lt_self (cavityU_pos d 0 hd le_rfl)
  filter_upwards [(kappa_continuousAt d 0 hd le_rfl).tendsto.eventually_const_lt hk,
    (cavityU_continuousAt d 0 hd le_rfl).tendsto.eventually_const_lt hu] with η h₀ h₁
  refine ⟨h₀.le,?_⟩
  rw [g,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact h₁.le.trans (le_abs_self _)
theorem small (d:ℕ) (hd:3≤d):∀ᶠ t:ℝ in 𝓝 0,scores d t:=by
  have hh (a b:ℝ) (hb:0<b):∀ᶠ t:ℝ in 𝓝 0,a*t≤b:=by
    have ht:Tendsto (fun t:ℝ=>a*t) (𝓝 0) (𝓝 0):=by simpa using (show ContinuousAt (fun t:ℝ=>a*t) 0 by fun_prop).tendsto
    exact ht.eventually_le_const hb
  filter_upwards [hh 1 (1/16) (by norm_num),hh (1+(d:ℝ)) (1/2) (by norm_num),hh (A d) (1/16) (by norm_num),
    hh (8*c d*A d) 1 zero_lt_one,hh (T d) 1 zero_lt_one,hh (c d*T d) (1/8) (by norm_num),
    hh 32 (u d) (u_pos d hd),hh (512*F d*(d:ℝ)^2) (1/2) (by norm_num),hh 960 (1/2) (by norm_num),
    hh 8 (k d/2) (half_pos (k_pos d hd))] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  exact ⟨by simpa using h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩
theorem curvature (d:ℕ) (η:ℝ) (hd:3≤d) (hη:0<η) (h1:η≤1):‖curv d η‖≤8:=by
  have hd':1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hz:‖((η:ℂ)*Complex.I)/(d:ℂ)‖≤1:=by
    rw [norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη,Complex.norm_natCast]
    exact (div_le_one (by linarith)).mpr (h1.trans hd')
  unfold curv;apply (norm_sub_le ..).trans
  rw [norm_mul,norm_pow,show ‖(4:ℂ)‖=(4:ℝ) by norm_num];nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2]
/-- Local hypotheses for the star/switch test actually used by the source theorem. -/
theorem conditions (N d:ℕ) (η E e t:ℝ) (hd:3≤d) (hη:0<η) (h1:η≤1)
  (he:0≤e) (hE:0≤E) (hte:e≤t) (htE:E≤t) (htN:1/(N:ℝ)≤t) (hs:scores d t)
  (hk:k d≤Vu.DefectUniformGraphTransportLedger.kappa d η) (hu:u d≤‖g d η‖):
  let m:=center d η;let L:=loss_j 1 m E;let κ:=kappa d L;let δ:=16*E
  L≤1 ∧ κ≤1 ∧ e≤1 ∧ ((1:ℕ):ℝ)*(‖m⁻¹‖*E)≤1/2 ∧ 0≤L ∧ 8*c d*L≤1 ∧ 0≤κ ∧ c d*κ≤1/8 ∧
  max E L≤1/16 ∧ δ≤1 ∧ 2*δ≤‖g d η‖ ∧ F d*(2*δ^2)*(d:ℝ)^2≤1/2 ∧ 6*(2*polynomialError N e)≤1/2 ∧
  ‖curv d η‖*e≤Vu.DefectUniformGraphTransportLedger.kappa d η/2:=by
  intro m L κ δ
  rcases hs with ⟨t₁,t₂,t₃,t₄,t₅,t₆,t₇,t₈,t₉,t₁₀⟩
  have hA:0≤A d:=by unfold A Lmul;positivity
  have hT:0≤Kmul d:=by unfold Kmul;positivity
  have hc:0≤c d:=Nat.cast_nonneg _
  have hF:0≤F d:=by unfold F Vu.DefectActualNativeNBInverse.factor;positivity
  have hL:0≤L:=by dsimp only [L];rw [root_exact];unfold Lmul;positivity
  have hw:L≤A d*t:=(root_uniform d 1 η 1 E hd hη h1 hE).trans (mul_le_mul_of_nonneg_left htE hA)
  have hL1:L≤1:=(hw.trans t₃).trans (by norm_num)
  have hκ:0≤κ:=by dsimp only [κ,kappa,Vu.DefectActualInsertionBlock.cap];positivity
  have hκ':κ≤T d*t:=(insertion d L hL hL1).trans ((mul_le_mul_of_nonneg_left hw hT).trans_eq (by unfold T;ring))
  have hE₁:E≤1:=by linarith only [htE,t₁]
  have hsq:E^2≤t:=by nlinarith only [mul_nonneg hE (sub_nonneg.mpr hE₁),htE]
  have hbb:=mul_le_mul_of_nonneg_left hsq (by positivity : 0≤512*F d*(d:ℝ)^2)
  have hcur:=mul_le_mul (curvature d η hd hη h1) hte he (by norm_num : (0:ℝ)≤8)
  have hn:20/(N:ℝ)≤20*t:=by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left htN (by norm_num : (0:ℝ)≤20)
  have he₁:e≤1:=by linarith only [hte,t₁]
  have hpoly: (28+16*(1+e))*e≤60*t:=(mul_le_mul (by linarith only [he₁]) hte he (by norm_num))
  refine ⟨hL1,hκ'.trans t₅,he₁,?_,hL,?_,hκ,?_,max_le (htE.trans t₁) (hw.trans t₃),?_,?_,?_,?_,?_⟩
  · simp only [Nat.cast_one,one_mul]
    exact (mul_le_mul (tree_inv d η 1 hd hη h1) htE hE (by positivity)).trans t₂
  · nlinarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0≤8*c d),t₄]
  · nlinarith only [mul_le_mul_of_nonneg_left hκ' hc,t₆]
  · dsimp only [δ];linarith only [htE,t₁]
  · dsimp only [δ];linarith only [htE,t₇,hu]
  · dsimp only [δ];nlinarith only [hbb,t₈]
  · unfold polynomialError;linarith only [hpoly,hn,t₉]
  · linarith only [hcur,t₁₀,hk]
#print axioms height
#print axioms small
#print axioms curvature
#print axioms conditions
end Vu.DefectActualTraceWindowScores
