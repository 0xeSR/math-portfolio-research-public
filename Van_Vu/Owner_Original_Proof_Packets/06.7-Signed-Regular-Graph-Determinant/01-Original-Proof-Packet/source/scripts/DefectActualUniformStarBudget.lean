import scripts.DefectActualUniformStarScales
/-! Explicit rate conversion of the actual finite ensemble budget. The
unpuncturing loss is quadratic in 1/(Nη), not 1/(Nη), and the possible
single-mate rejection loss always carries an extra original-error square. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualScalarStarMean Vu.DefectActualFixedRemoteJet Vu.DefectActualPairedEntryCap
  Vu.DefectActualUniformStarScales
namespace Vu.DefectActualUniformStarBudget
def finalC (n:ℕ) (L K B R M V:ℝ):ℝ:=
  let c:ℝ:=Fintype.card (I n)
  let W:=2*B+2*R
  4*(coeff n*c^2)*L^2*W+
    128*c*K^2*((n:ℝ)*(9*c^2*2)+(2*(2*V+M)+(n:ℝ)*162*c^12*W))
theorem bounded (N n j:ℕ) (m h:ℂ) (δ η L K B U L₀ K₀ B₀ R M V b:ℝ)
    (hδ:0≤δ) (hη:0≤η) (hL:0≤L) (hK:0≤K) (hB:0≤B) (hU:0≤U) (hb:0≤b)
    (_hL₀:0≤L₀) (_hK₀:0≤K₀) (hB₀:0≤B₀) (hR:0≤R) (hM:0≤M) (_hV:0≤V)
    (hx:normalized N η≤1) (hl:L≤L₀*δ) (hk:K≤K₀*δ) (hbb:B≤B₀)
    (hh:‖h‖+L≤2) (hr:rho N j m δ η≤R*(normalized N η)^2)
    (hm:mateErr N j m δ η≤M*normalized N η) (hu:U≤V*(normalized N η+b)):
    budget N n j m h δ η L K B U≤
      finalC n L₀ K₀ B₀ R M V*δ^2*(normalized N η+b)+64*R*(normalized N η)^2:=by
  let x:=normalized N η
  let t:=x+b
  let c:ℝ:=Fintype.card (I n)
  let W:=2*B/((N:ℝ)*η)+2*rho N j m δ η
  let W₀:=2*B₀+2*R
  have x0:0≤x:=by dsimp [x,normalized];positivity
  have t0:0≤t:=add_nonneg x0 hb
  have xt:x≤t:=le_add_of_nonneg_right hb
  have x2:x^2≤x:=by nlinarith [mul_nonneg x0 (sub_nonneg.mpr hx)]
  have c0:0≤c:=Nat.cast_nonneg _
  have hW:W≤W₀*t:=by
    have hxo:2*B/((N:ℝ)*η)=2*B*x:=by rw [div_eq_mul_inv];rfl
    have r1:rho N j m δ η≤R*t:=hr.trans (mul_le_mul_of_nonneg_left (x2.trans xt) hR)
    dsimp only [W,W₀]
    rw [hxo,add_mul]
    exact add_le_add (mul_le_mul (by linarith) xt x0 (by positivity)) ((mul_le_mul_of_nonneg_left r1 (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))
  have hWpos:0≤W:=by dsimp only [W,rho];positivity
  have hl':L^2≤L₀^2*δ^2:=by simpa only [mul_pow] using pow_le_pow_left₀ hL hl 2
  have hk':K^2≤K₀^2*δ^2:=by simpa only [mul_pow] using pow_le_pow_left₀ hK hk 2
  have hc:=coeff_nonneg n
  have core:coeff n*c^2*L^2*W≤coeff n*c^2*(L₀^2*δ^2)*(W₀*t):=
    mul_le_mul (mul_le_mul_of_nonneg_left hl' (mul_nonneg hc (sq_nonneg _))) hW hWpos (by positivity)
  have ratio:(‖h‖+L)/η/(N:ℝ)≤2*t:=by
    have hrat:(‖h‖+L)/η/(N:ℝ)=(‖h‖+L)*x:=by dsimp only [x,normalized];simp only [div_eq_mul_inv,mul_inv_rev];ring
    rw [hrat];exact mul_le_mul hh xt x0 (by norm_num)
  have m1:mateErr N j m δ η≤M*t:=hm.trans (mul_le_mul_of_nonneg_left xt hM)
  have rows: (n:ℝ)*(9*c^2*((‖h‖+L)/η/(N:ℝ)))+(2*(2*U+mateErr N j m δ η)+(n:ℝ)*162*c^12*W)≤
      (n:ℝ)*(9*c^2*(2*t))+(2*(2*(V*t)+M*t)+(n:ℝ)*162*c^12*(W₀*t)):=by gcongr
  have left0:0≤(n:ℝ)*(9*c^2*((‖h‖+L)/η/(N:ℝ)))+(2*(2*U+mateErr N j m δ η)+(n:ℝ)*162*c^12*W):=by unfold mateErr;positivity
  have wrows:=mul_le_mul (mul_le_mul_of_nonneg_left hk' (by positivity : 0≤128*c)) rows left0 (by positivity : 0≤128*c*(K₀^2*δ^2))
  have first:=add_le_add (mul_le_mul_of_nonneg_left core (by norm_num : (0:ℝ)≤2)) (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤32))
  have total:=add_le_add (mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ)≤2)) wrows
  refine total.trans_eq ?_
  unfold finalC
  change _=(4*(coeff n*c^2)*L₀^2*W₀+128*c*K₀^2*((n:ℝ)*(9*c^2*2)+(2*(2*V+M)+(n:ℝ)*162*c^12*W₀)))*δ^2*t+64*R*x^2
  change 2*(2*(coeff n*c^2*(L₀^2*δ^2)*(W₀*t))+32*(R*x^2))+128*c*(K₀^2*δ^2)*_ = _
  ring
#print axioms bounded
end Vu.DefectActualUniformStarBudget
