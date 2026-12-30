import AronssonNormalizedAxes
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]

theorem d_arcX_nonnegative (a t:K) (h:0≤a*a+(8/9)*t) :
    HasD (arcX a) t ((4/3)*cbrtSigned (arcX a t)) := by
  have h1:=d_pow3half_nonnegative _ h
  have h2:=d_linear (8/9) (a*a) t
  have earg:(8/9)*t+a*a=a*a+(8/9)*t:=by grind
  rw [←earg] at h1
  have h3:=d_comp pow3half (fun s=>(8/9)*s+a*a) t _ _ h1 h2
  have efun:(fun s:K=>pow3half ((8/9)*s+a*a))=arcX a:=by
    funext s
    unfold arcX
    congr 1
    grind
  rw [efun] at h3
  have hRoot:cbrtSigned (arcX a t)=sqrtK (a*a+(8/9)*t):=by
    unfold arcX pow3half
    exact cbrtSigned_cube _
  rw [hRoot,earg] at *
  have hEq:(3/2)*sqrtK (a*a+(8/9)*t)*(8/9)=(4/3)*sqrtK (a*a+(8/9)*t):=by grind
  rw [hEq] at h3
  exact h3

theorem normalized_middle (R σ s:K) (hR:0<R) (hσ:σ=1∨σ= -1)
    (hs:0≤s) (hT:s≤arcSpeed 0 R*hitTime R) :
    let c:=arcSpeed 0 R
    let γ:=fun t:K=>arc 0 R σ (t/c)
    0<gradNorm (γ s) ∧
      HasD (fun t=>(γ t).1) s (((4/3)*cbrtSigned (γ s).1)/gradNorm (γ s)) ∧
      HasD (fun t=>(γ t).2) s ((-(4/3)*cbrtSigned (γ s).2)/gradNorm (γ s)) := by
  let c:=arcSpeed 0 R
  have hc:0<c:=by
    have h0:arcSpeed 0 R=(4/3)*R:=by
      unfold arcSpeed
      rw [show (0:K)*0+R*R=R*R by grind,sqrt_square R (by grind)]
    change 0<arcSpeed 0 R
    rw [h0]
    exact OrderedRing.mul_pos (by grind) hR
  have hci:=positive_inv c hc
  have h1:=OrderedRing.mul_nonneg hs (by grind:0≤c⁻¹)
  have h2:=OrderedRing.mul_le_mul_of_nonneg_right hT (by grind:0≤c⁻¹)
  have hlow:0≤s/c:=by grind
  have hhigh:s/c≤hitTime R:=by
    change s*c⁻¹≤(c*hitTime R)*c⁻¹ at h2
    rw [show (c*hitTime R)*c⁻¹=hitTime R by grind] at h2
    have he:s/c=s*c⁻¹:=by grind
    rw [he]
    exact h2
  have hNorm:=arc_norm_constant 0 R σ (s/c) hσ hlow hhigh
  have hx:=d_arcX_nonnegative 0 (s/c) (by grind)
  have hy:=d_arcY R σ (s/c) hσ (by unfold hitTime at hhigh;grind)
  change 0<gradNorm (arc 0 R σ (s/c)) ∧
    HasD (fun t=>(arc 0 R σ (t/c)).1) s (((4/3)*cbrtSigned (arc 0 R σ (s/c)).1)/gradNorm (arc 0 R σ (s/c))) ∧
    HasD (fun t=>(arc 0 R σ (t/c)).2) s ((-(4/3)*cbrtSigned (arc 0 R σ (s/c)).2)/gradNorm (arc 0 R σ (s/c)))
  rw [hNorm]
  exact ⟨hc,d_scale_time _ s c _ hx,d_scale_time _ s c _ hy⟩

theorem d_local_agree (f g:K→K) (x d η:K) (hη:0<η)
    (H:HasD f x d) (heq:∀t:K,ab (t-x)<η→g t=f t) : HasD g x d := by
  apply hasD_of_ab
  intro ε hε
  obtain ⟨δ,hδ,hD⟩:=scalar_error_including_zero f x d ε hε H
  obtain ⟨q,hq,hqδ,hqη⟩:=minpos δ η hδ hη
  refine ⟨q,hq,?_⟩
  intro h hl hu hn
  have habh:=ab_small h q hq hl hu
  have hx:ab (x-x)<η:=by rw [show x-x=0 by grind,ab_eq_nonneg 0 (by grind)];exact hη
  have hh:ab (x+h-x)<η:=by rw [show x+h-x=h by grind];grind
  rw [heq x hx,heq (x+h) hh]
  exact hD h (by grind)

noncomputable def glue (f g:K→K) (x t:K) : K := by
  classical
  exact if t≤x then f t else g t

theorem d_piecewise_glue (f g:K→K) (x d:K) (Hf:HasD f x d) (Hg:HasD g x d)
    (heq:f x=g x) : HasD (glue f g x) x d := by
  classical
  apply hasD_of_ab
  intro ε he
  obtain ⟨δf,hδf,HF⟩:=hasD_to_ab _ _ _ Hf ε he
  obtain ⟨δg,hδg,HG⟩:=hasD_to_ab _ _ _ Hg ε he
  obtain ⟨δ,hδ,hδf',hδg'⟩:=minpos δf δg hδf hδg
  refine ⟨δ,hδ,?_⟩
  intro h hl hu hn
  change ab ((if x+h≤x then f (x+h) else g (x+h))-(if x≤x then f x else g x)-d*h)≤ε*ab h
  rw [if_pos (by grind:x≤x)]
  by_cases hh:x+h≤x
  · rw [if_pos hh]
    exact HF h (by grind) (by grind) hn
  · rw [if_neg hh,heq]
    exact HG h (by grind) (by grind) hn

noncomputable def fullTime (R:K) : K := arcSpeed 0 R*hitTime R
noncomputable def midCurve (R σ t:K) : K×K := arc 0 R σ (t/arcSpeed 0 R)
noncomputable def leftCurve (R σ t:K) : K×K := (0,σ*(cube R-t))
noncomputable def rightCurve (R t:K) : K×K := (cube R+t-fullTime R,0)

noncomputable def globalCurve (R σ t:K) : K×K := by
  classical
  exact if t≤0 then leftCurve R σ t else if t≤fullTime R then midCurve R σ t else rightCurve R t

theorem fullTime_positive (R:K) (hR:0<R) : 0<fullTime R := by
  have hc:arcSpeed 0 R=(4/3)*R:=by
    unfold arcSpeed
    rw [show (0:K)*0+R*R=R*R by grind,sqrt_square R (by grind)]
  have hb:0<hitTime R:=by unfold hitTime;have h:=OrderedRing.mul_pos hR hR;grind
  unfold fullTime
  rw [hc]
  exact OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) hR) hb

theorem left_mid_joint (R σ:K) (hR:0<R) :
    leftCurve R σ 0=midCurve R σ 0 := by
  unfold leftCurve midCurve
  rw [show (0:K)/arcSpeed 0 R=0 by grind,arc_start 0 R σ (by grind) (by grind)]
  unfold cube
  apply Prod.ext <;> grind

theorem mid_right_joint (R σ:K) (hR:0<R) :
    midCurve R σ (fullTime R)=rightCurve R (fullTime R) := by
  have hc:0<arcSpeed 0 R:=by
    unfold arcSpeed
    rw [show (0:K)*0+R*R=R*R by grind,sqrt_square R (by grind)]
    exact OrderedRing.mul_pos (by grind) hR
  unfold midCurve rightCurve
  rw [show fullTime R/arcSpeed 0 R=hitTime R by unfold fullTime;grind,arc_hit]
  rw [show (0:K)*0+R*R=R*R by grind,pow3half_square R (by grind)]
  apply Prod.ext <;> grind

theorem leftCurve_norm (R σ t:K) (hR:0<R) (hσ:σ=1∨σ= -1) (ht:t≤0) :
    gradNorm (leftCurve R σ t)=(4/3)*cbrtSigned (cube R-t) := by
  have hC:0<cube R:=by have h:=cube_lt 0 R (by grind) hR;unfold cube at *;grind
  have hP:0<cube R-t:=by grind
  let r:=cbrtSigned (cube R-t)
  have hr:0<r:=cbrtSigned_positive _ hP
  have he:cbrtSigned (σ*(cube R-t))=σ*r:=by
    rcases hσ with hs|hs
    · rw [hs,show (1:K)*(cube R-t)=cube R-t by grind]
      change r=1*r
      grind
    · rw [hs,show (-1:K)*(cube R-t)= -(cube R-t) by grind,cbrtSigned_neg]
      change -r=(-1)*r
      grind
  unfold gradNorm leftCurve
  change (4/3)*sqrtK (cbrtSigned 0*cbrtSigned 0+cbrtSigned (σ*(cube R-t))*cbrtSigned (σ*(cube R-t)))=(4/3)*r
  rw [cbrtSigned_zero,he]
  have hS:σ*σ=1:=by rcases hσ with hs|hs <;> rw [hs] <;> grind
  rw [show (0:K)*0+(σ*r)*(σ*r)=r*r by grind,sqrt_square r (by grind)]

theorem rightCurve_norm (R t:K) (hR:0<R) (ht:fullTime R≤t) :
    gradNorm (rightCurve R t)=(4/3)*cbrtSigned (cube R+t-fullTime R) := by
  have hC:0<cube R:=by have h:=cube_lt 0 R (by grind) hR;unfold cube at *;grind
  have hP:0<cube R+t-fullTime R:=by grind
  let r:=cbrtSigned (cube R+t-fullTime R)
  have hr:0<r:=cbrtSigned_positive _ hP
  unfold gradNorm rightCurve
  rw [cbrtSigned_zero]
  change (4/3)*sqrtK (r*r+0*0)=(4/3)*r
  rw [show r*r+(0:K)*0=r*r by grind,sqrt_square r (by grind)]

end
end R179Aronsson
