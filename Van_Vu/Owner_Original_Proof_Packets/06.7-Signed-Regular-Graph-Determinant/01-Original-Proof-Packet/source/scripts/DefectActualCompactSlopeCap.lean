import scripts.DefectActualCompactFixedScores
import scripts.DefectActualCompactReversalRoot
noncomputable section
open Vu.DefectActualCompactReversalRoot Vu.DefectActualWeightedCross
open Vu.DefectKestenMcKayCavityGlue Vu.DefectActualOldMarkedCavity Vu.DefectTransportCoefficient
open Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualCompactSlopeCap
theorem lower(d:ℕ)(η H:ℝ)(hd:3≤d)(hη:0<η)(hH:η≤H):
 0<4*cavityU d H ∧ 4*cavityU d H≤Vu.DefectActualCompactReversalRoot.slope d η:=by
 let u:=cavityU d η
 have hu:0<u:=cavityU_pos d η hd hη.le
 have hηnorm:‖g d η‖=u:=by rw [g,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
 have hU:cavityU d H≤u:=by simpa only [Vu.DefectActualCompactFixedScores.u,hηnorm] using Vu.DefectActualCompactFixedScores.height d η H hd hη hH
 have h1:u≤1:=by simpa only [hηnorm] using cavity_norm d η hd hη
 have h₂:1+u^2≤2:=by nlinarith only [mul_nonneg hu.le (sub_nonneg.mpr h1),h1]
 have hm:u≤2*mu d η:=by
   unfold mu;change u≤2*(u/(1+u^2))
   rw [←mul_div_assoc];apply (le_div_iff₀ (by positivity)).mpr
   exact (mul_le_mul_of_nonneg_left h₂ hu.le).trans_eq (by ring)
 have hb:0<bond d η:=(centre d η hd hη).2.1
 have hn:0≤4*η*bond d η/(d:ℝ):=by positivity
 exact ⟨mul_pos (by norm_num) (cavityU_pos d H hd (hη.le.trans hH)),by unfold Vu.DefectActualCompactReversalRoot.slope;linarith only [hU,hm,hn]⟩
theorem cross(N d:ℕ)(η:ℝ)(hd:1≤d):‖R0 (N:=N) (d:=d) η‖≤1/(N:ℝ):=by
 have hd':1≤(d:ℝ):=by exact_mod_cast hd
 have hk:(d:ℝ)≤‖(d:ℂ)-(η:ℂ)*Complex.I‖:=by simpa using Complex.re_le_norm ((d:ℂ)-(η:ℂ)*Complex.I)
 unfold R0;rw [norm_div,norm_one,norm_mul,Complex.norm_natCast]
 rcases eq_or_ne N 0 with rfl|hn
 · simp
 · have hpos:0<(N:ℝ):=by exact_mod_cast (Nat.pos_of_ne_zero hn)
   apply one_div_le_one_div_of_le hpos
   simpa only [mul_one] using mul_le_mul_of_nonneg_left (hd'.trans hk) hpos.le
#print axioms lower
#print axioms cross
end Vu.DefectActualCompactSlopeCap
