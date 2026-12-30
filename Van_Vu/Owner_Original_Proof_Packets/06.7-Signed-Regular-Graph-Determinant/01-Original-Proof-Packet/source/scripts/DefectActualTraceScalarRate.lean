import scripts.DefectActualNativeVarianceRate
/-! Algebra for the integrated annealed trace rate. The small source discrepancy
multiplies the old-edge energy: it does not appear alone. -/
noncomputable section
open Vu.DefectActualSharpTraceLedger
namespace Vu.DefectActualTraceScalarRate
def innerC (B W:ℝ):ℝ:=constant B*96*(W+B)+1
def C (B W K:ℝ):ℝ:=8/K^2*(8*(80640+120*innerC B W)+1936)
def rhs (x v e E k B W J:ℝ):ℝ:=8/k^2*(8*(4*(28+16*(1+e))*336*E*x+
  (2*((28+16*(1+e))*e+20*v))*(constant B*(32*(3*W+3*(B*x)))+J))+(4*(3+4*(1+e))*v)^2)
theorem scalar (x v e E k K B B₀ W W₀ J b:ℝ) (hx:0≤x) (hv:0≤v) (he:0≤e) (he1:e≤1)
    (hE:0≤E) (hb:0≤b) (hB:0≤B) (hBB:B≤B₀) (hW:W≤W₀*(x+b)) (hW₀:0≤W₀) (hJ:J≤b) (hK:0<K) (hKk:K≤k):
    rhs x v e E k B W J≤C B₀ W₀ K*(E*x+(e+v)*(x+b)+v^2):=by
  let S:=x+b
  let T:=E*x+(e+v)*S+v^2
  have hS:0≤S:=add_nonneg hx hb
  have hT:0≤T:=by dsimp only [T];positivity
  have hB₀:0≤B₀:=hB.trans hBB
  have hconst:constant B≤constant B₀:=by unfold constant;gcongr
  have hc:B*x≤B₀*S:=mul_le_mul hBB (le_add_of_nonneg_right hb) hx hB₀
  have ht:32*(3*W+3*(B*x))≤96*(W₀+B₀)*S:=by
    change W≤W₀*S at hW
    nlinarith only [hW,hc]
  have hJ':J≤S:=hJ.trans (le_add_of_nonneg_left hx)
  have hbc:0≤constant B:=by unfold constant;positivity
  have hz:constant B*(32*(3*W+3*(B*x)))+J≤ innerC B₀ W₀*S:=by
    apply (add_le_add (mul_le_mul_of_nonneg_left ht hbc) hJ').trans
    apply (add_le_add_right (mul_le_mul_of_nonneg_right hconst (by positivity : 0≤96*(W₀+B₀)*S)) S).trans_eq
    unfold innerC;ring
  have hl:28+16*(1+e)≤60:=by linarith
  have h₁:4*(28+16*(1+e))*336*E*x≤80640*(E*x):=by
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hE) hx;linarith only [hh]
  have h₂:2*((28+16*(1+e))*e+20*v)≤120*(e+v):=by nlinarith only [mul_le_mul_of_nonneg_right hl he,hv]
  have hinner:0≤ innerC B₀ W₀:=by unfold innerC constant;positivity
  have hw:2*((28+16*(1+e))*e+20*v)*(constant B*(32*(3*W+3*(B*x)))+J)≤120*innerC B₀ W₀*((e+v)*S):=by
    exact ((mul_le_mul_of_nonneg_left hz (by positivity)).trans (mul_le_mul_of_nonneg_right h₂ (mul_nonneg hinner hS))).trans_eq (by ring)
  have h₃:(4*(3+4*(1+e))*v)^2≤1936*v^2:=by
    have hh:=pow_le_pow_left₀ (show 0≤4*(3+4*(1+e))*v by positivity) (mul_le_mul_of_nonneg_right (show 4*(3+4*(1+e))≤44 by linarith) hv) 2
    nlinarith only [hh]
  have hE':E*x≤T:=by dsimp [T];linarith only [mul_nonneg (add_nonneg he hv) hS,sq_nonneg v]
  have hZ':(e+v)*S≤T:=by dsimp [T];linarith only [mul_nonneg hE hx,sq_nonneg v]
  have hv':v^2≤T:=by dsimp [T];linarith only [mul_nonneg hE hx,mul_nonneg (add_nonneg he hv) hS]
  have htot:=add_le_add (mul_le_mul_of_nonneg_left (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hE' (by norm_num))) (hw.trans (mul_le_mul_of_nonneg_left hZ' (by positivity)))) (by norm_num : (0:ℝ)≤8)) (h₃.trans (mul_le_mul_of_nonneg_left hv' (by norm_num)))
  have hden:8/k^2≤8/K^2:=div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hK) (pow_le_pow_left₀ hK.le hKk 2)
  unfold rhs C
  exact ((mul_le_mul_of_nonneg_left htot (div_nonneg (by norm_num) (sq_nonneg _))).trans (mul_le_mul_of_nonneg_right hden (by positivity))).trans_eq (by change _=_*T;ring)
#print axioms scalar
end Vu.DefectActualTraceScalarRate
