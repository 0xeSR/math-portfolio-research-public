import scripts.DefectActualAcceptedLogJet
/-! Simultaneous first-order Taylor controls for the two observables
entering the variance/old-numerator covariance. The error scale is
quadratic in the physical ten-coordinate norm, not the HY supremum. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectAlternateNumeratorJet Vu.DefectActualLogCoordinateBounds Vu.DefectActualPhysicalLogTaylor
namespace Vu.DefectActualPairIntrinsicJet
theorem old_bound (m p:ℂ) (x:X) (hm:‖m‖≤1) (hp:‖p‖≤1):
    ‖l m p (x 0) (x 1) (x 2)‖≤5*‖x‖ ∧ ‖q2 (x 0) (x 1) (x 2)‖≤2*‖x‖^2:=by
  let t:=‖x‖;have ht:0≤t:=norm_nonneg _
  have hh(i:Fin 10):‖x i‖≤t:=norm_le_pi_norm x i
  have h₁:‖1-2*p‖≤3:=by apply (norm_sub_le ..).trans;rw [norm_one,norm_mul,Complex.norm_ofNat];linarith only [hp]
  constructor
  · unfold l;apply (norm_add_le ..).trans;rw [norm_mul,norm_mul]
    have ha:‖x 0+x 1‖≤2*t:=by linarith only [norm_add_le (x 0) (x 1),hh 0,hh 1]
    linarith only [mul_le_mul hm ha (norm_nonneg _) zero_le_one,mul_le_mul h₁ (hh 2) (norm_nonneg _) (by norm_num:0≤(3:ℝ))]
  · unfold q2;apply (norm_sub_le ..).trans;rw [norm_mul,norm_pow]
    nlinarith only [mul_le_mul (hh 0) (hh 1) (norm_nonneg _) ht,pow_le_pow_left₀ (norm_nonneg _) (hh 2) 2]
theorem joint:∃C:ℝ,0≤C ∧∀(m p:ℂ)(x:X),Vu.DefectActualAlternateNumerator.q m m p=0→‖m‖≤1→‖p‖≤1→‖x‖≤1→
  let D:=den m p 1 x;let d:=d1 m p x;let ℓ:=l m p (x 0) (x 1) (x 2);let Q:=ℓ+q2 (x 0) (x 1) (x 2)
  ‖D-1‖≤1/2→|Real.log ‖D‖|≤C*‖x‖ ∧ |Real.log ‖D‖-d.re|≤C*‖x‖^2 ∧ ‖Q‖≤C*‖x‖ ∧ ‖Q-ℓ‖≤C*‖x‖^2:=by
  obtain ⟨K,hK,h⟩:=bound
  let C:=7+3*K+(2*K)^2+K;have hC:0≤C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩;intro m p x hq hm hp h1 D d ℓ Q hw
  let t:=‖x‖;let w:=D-1;let j:=d2 x
  have ht:0≤t:=norm_nonneg _;have hsmall:t^2≤t:=by nlinarith only [mul_nonneg ht (sub_nonneg.mpr h1)]
  have hD:1+w=D:=by unfold w;ring
  have he:w=d+j:=by unfold w D d j;rw [den_expand m p 1 x hq];ring
  obtain ⟨hd,hj⟩:=h m p x hm hp
  have ha:‖w‖≤2*K*t:=by rw [he];nlinarith only [norm_add_le d j,hd,hj,mul_le_mul_of_nonneg_left hsmall hK]
  have hz:=old_bound m p x hm hp;have h₇:(7:ℝ)≤C:=by unfold C;nlinarith only [hK,sq_nonneg (2*K)]
  refine ⟨?_,?_,?_,?_⟩
  · rw [←hD];apply (size w hw).trans;(apply le_trans (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ)≤3/2)))
    unfold C;nlinarith only [mul_nonneg (sq_nonneg (2*K)) ht,mul_nonneg hK ht,ht]
  · have hs:|Real.log ‖D‖-w.re|≤‖w‖^2:=by simpa only [hD] using (second w hw).1
    have hr:|w.re-d.re|≤K*t^2:=by rw [he,Complex.add_re,add_sub_cancel_left];exact (Complex.abs_re_le_norm _).trans hj
    have htri:=abs_add_le (Real.log ‖D‖-w.re) (w.re-d.re);rw [sub_add_sub_cancel] at htri
    have hsq:=pow_le_pow_left₀ (norm_nonneg _) ha 2
    change |Real.log ‖D‖-d.re|≤C*t^2
    unfold C;nlinarith only [htri,hs,hsq,hr,sq_nonneg t,mul_nonneg hK (sq_nonneg t)]
  · have hy:=norm_add_le ℓ (q2 (x 0) (x 1) (x 2))
    apply le_trans (b:=7*t) (by linarith only [hy,hz.1,hz.2,hsmall]);exact mul_le_mul_of_nonneg_right h₇ ht
  · unfold Q;rw [add_sub_cancel_left];exact hz.2.trans (mul_le_mul_of_nonneg_right (by linarith only [h₇]:2≤C) (sq_nonneg _))
#print axioms old_bound
#print axioms joint
end Vu.DefectActualPairIntrinsicJet
