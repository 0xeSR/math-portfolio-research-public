import AronssonGlobalGradient
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]

theorem arcSpeed_zero_left (R:K) (hR:0≤R) : arcSpeed 0 R=(4/3)*R := by
  unfold arcSpeed
  rw [show (0:K)*0+R*R=R*R by grind,sqrt_square R hR]

theorem globalCurve_left (R σ t:K) (ht:t≤0) : globalCurve R σ t=leftCurve R σ t := by
  classical
  unfold globalCurve
  rw [if_pos ht]

theorem globalCurve_mid (R σ t:K) (hR:0<R) (ht:0≤t) (hT:t≤fullTime R) :
    globalCurve R σ t=midCurve R σ t := by
  classical
  by_cases he:t=0
  · rw [he,globalCurve_left R σ 0 (by grind),left_mid_joint R σ hR]
  · unfold globalCurve
    rw [if_neg (by grind),if_pos hT]

theorem globalCurve_right (R σ t:K) (hR:0<R) (hT:fullTime R≤t) :
    globalCurve R σ t=rightCurve R t := by
  classical
  have hpos:=fullTime_positive R hR
  by_cases he:t=fullTime R
  · rw [he,globalCurve_mid R σ _ hR (by grind) (by grind),mid_right_joint R σ hR]
  · unfold globalCurve
    rw [if_neg (by grind),if_neg (by grind)]

theorem gradNorm_global_mid (R σ t:K) (hR:0<R) (hσ:σ=1∨σ= -1)
    (ht:0≤t) (hT:t≤fullTime R) : gradNorm (globalCurve R σ t)=arcSpeed 0 R := by
  rw [globalCurve_mid R σ t hR ht hT]
  unfold midCurve
  let c:=arcSpeed 0 R
  have hc:0<c:=by unfold c;rw [arcSpeed_zero_left R (by grind)];exact OrderedRing.mul_pos (by grind) hR
  have hi:=positive_inv c hc
  have h1:=OrderedRing.mul_nonneg ht (by grind:0≤c⁻¹)
  change t≤c*hitTime R at hT
  have h2:=OrderedRing.mul_le_mul_of_nonneg_right hT (by grind:0≤c⁻¹)
  rw [show (c*hitTime R)*c⁻¹=hitTime R by grind] at h2
  exact arc_norm_constant 0 R σ _ hσ (by grind) (by grind)

theorem cbrtSigned_mono_nonneg (x y:K) (hx:0≤x) (hxy:x≤y) :
    cbrtSigned x≤cbrtSigned y := by
  exact cube_reflect_le _ _ (cbrtSigned_nonneg _ (by grind))
    (by rw [cube_cbrtSigned,cube_cbrtSigned];exact hxy)

theorem norm_global_left (R σ s t:K) (hR:0<R) (hσ:σ=1∨σ= -1) (hst:s≤t) (ht:t≤0) :
    gradNorm (globalCurve R σ t)≤gradNorm (globalCurve R σ s) := by
  rw [globalCurve_left R σ s (by grind),globalCurve_left R σ t ht,
      leftCurve_norm R σ s hR hσ (by grind),leftCurve_norm R σ t hR hσ ht]
  have hC:0<cube R:=by have h:=cube_lt 0 R (by grind) hR;unfold cube at *;grind
  have h:=cbrtSigned_mono_nonneg (cube R-t) (cube R-s) (by grind) (by grind)
  grind

theorem norm_global_right (R σ s t:K) (hR:0<R) (hs:fullTime R≤s) (hst:s≤t) :
    gradNorm (globalCurve R σ s)≤gradNorm (globalCurve R σ t) := by
  rw [globalCurve_right R σ s hR hs,globalCurve_right R σ t hR (by grind),
      rightCurve_norm R s hR hs,rightCurve_norm R t hR (by grind)]
  have hC:0<cube R:=by have h:=cube_lt 0 R (by grind) hR;unfold cube at *;grind
  have h:=cbrtSigned_mono_nonneg (cube R+s-fullTime R) (cube R+t-fullTime R) (by grind) (by grind)
  grind

theorem norm_global_away (R σ c:K) (hR:0<R) (hσ:σ=1∨σ= -1)
    (hc0:0≤c) (hcT:c≤fullTime R) :
    (∀s t:K,s≤t→t≤c→gradNorm (globalCurve R σ t)≤gradNorm (globalCurve R σ s))∧
    (∀s t:K,c≤s→s≤t→gradNorm (globalCurve R σ s)≤gradNorm (globalCurve R σ t)) := by
  constructor
  · intro s t hst htc
    by_cases ht:t≤0
    · exact norm_global_left R σ s t hR hσ hst ht
    · have hT:=gradNorm_global_mid R σ t hR hσ (by grind) (by grind)
      by_cases hs:0≤s
      · rw [hT,gradNorm_global_mid R σ s hR hσ hs (by grind)]
        grind
      · have hn:=norm_global_left R σ s 0 hR hσ (by grind) (by grind)
        rw [gradNorm_global_mid R σ 0 hR hσ (by grind) (by grind)] at hn
        rw [hT]
        exact hn
  · intro s t hcs hst
    by_cases hs:fullTime R≤s
    · exact norm_global_right R σ s t hR hs hst
    · have hS:=gradNorm_global_mid R σ s hR hσ (by grind) (by grind)
      by_cases ht:t≤fullTime R
      · rw [hS,gradNorm_global_mid R σ t hR hσ (by grind) ht]
        grind
      · have hn:=norm_global_right R σ (fullTime R) t hR (by grind) (by grind)
        rw [gradNorm_global_mid R σ (fullTime R) hR hσ (by grind) (by grind)] at hn
        rw [hS]
        exact hn

theorem globalCurve_contains_arc (a b σ t:K) (ha:0<a) (_hb:0≤b)
    (ht:0≤t) (hT:t≤hitTime b) :
    let R:=sqrtK (a*a+b*b)
    let c:=arcSpeed 0 R
    globalCurve R σ (c*(hitTime a+t))=arc a b σ t := by
  let R:=sqrtK (a*a+b*b)
  let c:=arcSpeed 0 R
  have hR:0<R:=sqrt_positive _ (by have h:=OrderedRing.mul_pos ha ha;have hh:=sq_nonneg b;grind)
  have hRs:R*R=a*a+b*b:=(sqrt_spec _ (by have h:=sq_nonneg a;have hh:=sq_nonneg b;grind)).2
  have hc:0<c:=by unfold c;rw [arcSpeed_zero_left R (by grind)];exact OrderedRing.mul_pos (by grind) hR
  have haT:0<hitTime a:=by unfold hitTime;have h:=OrderedRing.mul_pos ha ha;grind
  have hS:0≤c*(hitTime a+t):=OrderedRing.mul_nonneg (by grind) (by grind)
  have hUpper:hitTime a+t≤hitTime R:=by unfold hitTime at *;grind
  have hm:=OrderedRing.mul_le_mul_of_nonneg_left hUpper (by grind:0≤c)
  change globalCurve R σ (c*(hitTime a+t))=arc a b σ t
  rw [globalCurve_mid R σ _ hR hS hm]
  unfold midCurve
  change arc 0 R σ ((c*(hitTime a+t))/c)=arc a b σ t
  rw [show (c*(hitTime a+t))/c=hitTime a+t by grind]
  unfold arc arcX arcY
  have h1:(0:K)*0+(8/9)*(hitTime a+t)=a*a+(8/9)*t:=by unfold hitTime;grind
  have h2:R*R-(8/9)*(hitTime a+t)=b*b-(8/9)*t:=by unfold hitTime;grind
  rw [h1,h2]

theorem globalCurve_contains_axis (a x σ:K) (ha:0<a) (hx:cube a≤x) :
    globalCurve a σ (fullTime a+x-cube a)=(x,0) := by
  rw [globalCurve_right a σ _ ha (by grind)]
  unfold rightCurve
  apply Prod.ext <;> grind

end
end R179Aronsson
