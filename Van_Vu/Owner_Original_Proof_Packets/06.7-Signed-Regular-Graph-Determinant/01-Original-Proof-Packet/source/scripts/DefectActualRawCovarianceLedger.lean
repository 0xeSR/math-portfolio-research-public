import scripts.DefectActualAlternateJetTraceForm
import scripts.DefectActualTransformedCovariance
/-! Pointwise-in-graph, simultaneous leading/all-off-diagonal covariance
law for the literal oriented-edge resolvent entries. Its holomorphic
ledger contains the actual integrably negligible differentiated trace. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectUniformGraphEndpoint Vu.DefectActualEdgeResolventMoments Vu.DefectActualConditionalSwitchDrift Vu.DefectActualWeightedCross
 Vu.DefectActualCovarianceTraces Vu.DefectActualAlternateJetTraceForm Vu.DefectActualQuadraticTraceTail
namespace Vu.DefectActualRawCovarianceLedger
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
variable {N d:ℕ}
def stat (G:Graph N d) (η:ℝ):ℝ:=1+‖signal G η‖+size G η
def hol (G:Graph N d) (η:ℝ) (i i' j j':Bool):ℂ:=
   𝔼 e:Edge G,𝔼 f:Edge G,C G η i j e f*C G η i' j' e f
def ses (G:Graph N d) (η:ℝ) (i i' j j':Bool):ℂ:=
   𝔼 e:Edge G,𝔼 f:Edge G,C G η i j e f*star (C G η i' j' e f)
def lead (G:Graph N d) (η:ℝ) (i i' j j':Bool):ℂ:=
   if (i=i' ∧ j=j') then ((signal G η).im/η:ℝ) else 0
theorem coords (G:Graph N d) (η:ℝ) (hN:0<N) (hd:0<d) (hη:0<η) (i i' j j':Bool):
    let n:ℂ:=N;let u:ℂ:=(d:ℂ)⁻¹;let z:=Z η;let m:=signal G η;let T:=diffTrace G η
    n*hol G η i i' j j'=choose3 i i' j j' T (u*(m+z*T)) (u^2*(1+2*z*m+z^2*T)):=by
  intro n u z m T
  have hn:n≠0:=by change (N:ℂ)≠0;exact_mod_cast hN.ne'
  rw [hol,holomorphic_covariance G hd η hη]
  by_cases hi:i=i' <;> by_cases hj:j=j' <;> simp only [choose3,hi,hj,if_pos,if_neg,if_true,if_false]
  · exact scale0 _ _ hn
  · exact scale1 _ _ _ _ _ hn
  · exact scale1 _ _ _ _ _ hn
  · exact scale2 _ _ _ _ _ hn
theorem both (G:Graph N d) (η:ℝ) (hN:0<N) (hd:0<d) (hη:0<η) (i i' j j':Bool):
    let n:ℂ:=N;let u:ℂ:=(d:ℂ)⁻¹;let m:=signal G η
    n*ses G η i i' j j'=choose3 i i' j j' ((m.im/η:ℝ):ℂ) (u*(m.re:ℂ)) (u^2*(1-(η:ℂ)*(m.im:ℂ))):=by
  intro n u m
  have hn:n≠0:=by change (N:ℂ)≠0;exact_mod_cast hN.ne'
  have hr:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
  have him:m.im=(resolvent G η).trace.im/(N:ℝ):=Complex.div_ofReal_im ..
  have hre:m.re=(resolvent G η).trace.re/(N:ℝ):=Complex.div_ofReal_re ..
  rw [ses,conjugated_covariance G hd η hη,him,hre]
  push_cast
  by_cases hi:i=i' <;> by_cases hj:j=j' <;> simp only [choose3,hi,hj,if_pos,if_neg,if_true,if_false]
  all_goals dsimp only [n,u] at *;rw [scale0 _ _ hn];field_simp [hn,hr,hη.ne'] <;> ring <;> field_simp [hn]
theorem norm_bounds (G:Graph N d) (η:ℝ) (hN:0<N) (hd:0<d) (hη:0<η) (h1:η≤1) (i i' j j':Bool):
  ‖(N:ℂ)*hol G η i i' j j'‖≤3*stat G η ∧
  ‖(N:ℂ)*ses G η i i' j j'-lead G η i i' j j'‖≤1+‖signal G η‖:=by
  let m:=signal G η;let T:=diffTrace G η;let u:ℂ:=(d:ℂ)⁻¹;let z:=Z η
  have hu:‖u‖≤1:=by rw [show ‖u‖=(d:ℝ)⁻¹ by simp [u]];exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1≤d by omega))
  have hz:‖z‖≤1:=by simpa only [z,Z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη,Complex.norm_I,mul_one] using h1
  have hm₁:=Complex.abs_re_le_norm m;have hm₂:=Complex.abs_im_le_norm m
  have h₁:‖u*(m+z*T)‖≤‖m‖+‖T‖:=by
    rw [norm_mul];apply (mul_le_of_le_one_left (norm_nonneg _) hu).trans
    apply (norm_add_le ..).trans;rw [norm_mul];exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) hz) _
  have h₂:‖u^2*(1+2*z*m+z^2*T)‖≤1+2*‖m‖+‖T‖:=by
    rw [norm_mul,norm_pow];apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)).trans
    apply (norm_add_le ..).trans;apply add_le_add
    · apply (norm_add_le ..).trans;simp only [norm_one,norm_mul,Complex.norm_ofNat]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith only [hz]) (norm_nonneg m)) _
    · rw [norm_mul,norm_pow];exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have hc₁:‖u*(m.re:ℂ)‖≤‖m‖:=by rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (by simpa using hm₁)
  have hc₂:‖u^2*(1-(η:ℂ)*(m.im:ℂ))‖≤1+‖m‖:=by
    rw [norm_mul,norm_pow];apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)).trans
    apply (norm_sub_le ..).trans;rw [norm_one,norm_mul];apply add_le_add_left
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa [abs_of_pos hη] using h1)).trans (by simpa using hm₂)
  rw [coords G η hN hd hη,both G η hN hd hη]
  change ‖choose3 i i' j j' T (u*(m+z*T)) (u^2*(1+2*z*m+z^2*T))‖≤3*(1+‖m‖+‖T‖) ∧ _
  by_cases hi:i=i' <;> by_cases hj:j=j' <;> simp only [choose3,lead,hi,hj,and_self,if_pos,if_neg,if_true,if_false,and_false,false_and,true_and,sub_self,norm_zero,sub_zero]
  all_goals constructor <;> first | exact hc₂ | linarith only [h₁,h₂,hc₁,norm_nonneg m,norm_nonneg T]
#print axioms coords
#print axioms both
#print axioms norm_bounds
end Vu.DefectActualRawCovarianceLedger
