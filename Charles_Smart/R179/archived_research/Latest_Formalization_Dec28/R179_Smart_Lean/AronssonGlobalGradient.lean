import AronssonGlobalCurve
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]

def NormalizedAt (γ:K→K×K) (t:K) : Prop :=
  0<gradNorm (γ t)∧
    HasD (fun s=>(γ s).1) t (((4/3)*cbrtSigned (γ t).1)/gradNorm (γ t)) ∧
    HasD (fun s=>(γ s).2) t ((-(4/3)*cbrtSigned (γ t).2)/gradNorm (γ t))

theorem normalized_left (R σ t:K) (hR:0<R) (hσ:σ=1∨σ= -1) (ht:t≤0) :
    NormalizedAt (leftCurve R σ) t := by
  have hC:0<cube R:=by have h:=cube_lt 0 R (by grind) hR;unfold cube at *;grind
  have hP:0<cube R-t:=by grind
  let r:=cbrtSigned (cube R-t)
  have hr:0<r:=cbrtSigned_positive _ hP
  have hS:cbrtSigned (σ*(cube R-t))=σ*r:=by
    rcases hσ with hs|hs
    · rw [hs,show (1:K)*(cube R-t)=cube R-t by grind]
      change r=1*r;grind
    · rw [hs,show (-1:K)*(cube R-t)= -(cube R-t) by grind,cbrtSigned_neg]
      change -r=(-1)*r;grind
  unfold NormalizedAt
  rw [leftCurve_norm R σ t hR hσ ht]
  have hn:0<(4/3)*r:=OrderedRing.mul_pos (by grind) hr
  refine ⟨hn,?_,?_⟩
  · change HasD (fun _:K=>0) t (((4/3)*cbrtSigned 0)/((4/3)*r))
    rw [cbrtSigned_zero,show ((4/3)*(0:K))/((4/3)*r)=0 by grind]
    have h:=d_linear (0:K) 0 t
    have he:(fun s:K=>0*s+0)=(fun _=>0):=by funext s;grind
    rw [he] at h
    exact h
  · change HasD (fun s:K=>σ*(cube R-s)) t ((-(4/3)*cbrtSigned (σ*(cube R-t)))/((4/3)*r))
    rw [hS,show (-(4/3)*(σ*r))/((4/3)*r)= -σ by grind]
    have h:=d_linear (-σ) (σ*cube R) t
    have he:(fun s:K=>-σ*s+σ*cube R)=(fun s=>σ*(cube R-s)):=by funext s;grind
    rw [he] at h
    exact h

theorem normalized_right (R t:K) (hR:0<R) (ht:fullTime R≤t) :
    NormalizedAt (rightCurve R) t := by
  have hC:0<cube R:=by have h:=cube_lt 0 R (by grind) hR;unfold cube at *;grind
  have hP:0<cube R+t-fullTime R:=by grind
  let r:=cbrtSigned (cube R+t-fullTime R)
  have hr:0<r:=cbrtSigned_positive _ hP
  have hn:0<(4/3)*r:=OrderedRing.mul_pos (by grind) hr
  unfold NormalizedAt
  rw [rightCurve_norm R t hR ht]
  refine ⟨hn,?_,?_⟩
  · change HasD (fun s:K=>cube R+s-fullTime R) t (((4/3)*r)/((4/3)*r))
    rw [show ((4/3)*r)/((4/3)*r)=1 by grind]
    have h:=d_linear (1:K) (cube R-fullTime R) t
    have he:(fun s:K=>1*s+(cube R-fullTime R))=(fun s=>cube R+s-fullTime R):=by funext s;grind
    rw [he] at h
    exact h
  · change HasD (fun _:K=>0) t ((-(4/3)*cbrtSigned 0)/((4/3)*r))
    rw [cbrtSigned_zero,show (-(4/3)*(0:K))/((4/3)*r)=0 by grind]
    have h:=d_linear (0:K) 0 t
    have he:(fun s:K=>0*s+0)=(fun _=>0):=by funext s;grind
    rw [he] at h
    exact h

noncomputable def glueCurve (f g:K→K×K) (x t:K) : K×K := by
  classical
  exact if t≤x then f t else g t

theorem glueCurve_left (f g:K→K×K) (x t:K) (ht:t≤x) : glueCurve f g x t=f t := by
  classical
  unfold glueCurve
  rw [if_pos ht]

theorem glueCurve_right (f g:K→K×K) (x t:K) (ht:x<t) : glueCurve f g x t=g t := by
  classical
  unfold glueCurve
  rw [if_neg (by grind)]

theorem normalized_local_agree (f g:K→K×K) (t η:K) (hη:0<η)
    (H:NormalizedAt f t) (heq:∀s:K,ab (s-t)<η→g s=f s) : NormalizedAt g t := by
  have h0:ab (t-t)<η:=by rw [show t-t=0 by grind,ab_eq_nonneg 0 (by grind)];exact hη
  have ht:=heq t h0
  unfold NormalizedAt at *
  rw [ht]
  exact ⟨H.1,d_local_agree _ _ _ _ η hη H.2.1 (fun s hs=>congrArg Prod.fst (heq s hs)),
      d_local_agree _ _ _ _ η hη H.2.2 (fun s hs=>congrArg Prod.snd (heq s hs))⟩

theorem normalized_glue_left (f g:K→K×K) (x t:K) (ht:t<x) (H:NormalizedAt f t) :
    NormalizedAt (glueCurve f g x) t := by
  apply normalized_local_agree f _ t (x-t) (by grind) H
  intro s hs
  have hb:=ab_from_small _ _ (by grind:x-t>0) hs
  exact glueCurve_left _ _ _ _ (by grind)

theorem normalized_glue_right (f g:K→K×K) (x t:K) (ht:x<t) (H:NormalizedAt g t) :
    NormalizedAt (glueCurve f g x) t := by
  apply normalized_local_agree g _ t (t-x) (by grind) H
  intro s hs
  have hb:=ab_from_small _ _ (by grind:t-x>0) hs
  exact glueCurve_right _ _ _ _ (by grind)

theorem normalized_glue_joint (f g:K→K×K) (x:K)
    (Hf:NormalizedAt f x) (Hg:NormalizedAt g x) (heq:f x=g x) :
    NormalizedAt (glueCurve f g x) x := by
  unfold NormalizedAt at *
  rw [glueCurve_left f g x x (by grind)]
  rw [←heq] at Hg
  refine ⟨Hf.1,?_,?_⟩
  · have h:=d_piecewise_glue (fun s=>(f s).1) (fun s=>(g s).1) x _ Hf.2.1 Hg.2.1 (congrArg Prod.fst heq)
    have hEq:(glue (fun s=>(f s).1) (fun s=>(g s).1) x)=(fun s=>(glueCurve f g x s).1):=by
      classical
      funext s
      unfold glue glueCurve
      split <;> grind
    rw [hEq] at h
    exact h
  · have h:=d_piecewise_glue (fun s=>(f s).2) (fun s=>(g s).2) x _ Hf.2.2 Hg.2.2 (congrArg Prod.snd heq)
    have hEq:(glue (fun s=>(f s).2) (fun s=>(g s).2) x)=(fun s=>(glueCurve f g x s).2):=by
      classical
      funext s
      unfold glue glueCurve
      split <;> grind
    rw [hEq] at h
    exact h

theorem globalCurve_glue (R σ:K) :
    globalCurve R σ=glueCurve (leftCurve R σ) (glueCurve (midCurve R σ) (rightCurve R) (fullTime R)) 0 := by
  classical
  funext s
  unfold globalCurve glueCurve
  rfl

/-- Entire normalized gradient curve through a quadrant arc, including both
    differentiable transitions to coordinate axes. -/
theorem globalCurve_normalized (R σ t:K) (hR:0<R) (hσ:σ=1∨σ= -1) :
    NormalizedAt (globalCurve R σ) t := by
  have hT:=fullTime_positive R hR
  rw [globalCurve_glue]
  let f:=leftCurve R σ
  let m:=midCurve R σ
  let g:=rightCurve R
  let T:=fullTime R
  let j:=glueCurve m g T
  have hnM:∀s:K,0≤s→s≤T→NormalizedAt m s:=fun s hs hst=>normalized_middle R σ s hR hσ hs hst
  have hnJ:∀s:K,0≤s→NormalizedAt j s:=by
    intro s hs
    by_cases h1:s<T
    · exact normalized_glue_left m g T s h1 (hnM s hs (by grind))
    · by_cases he:s=T
      · rw [he]
        exact normalized_glue_joint m g T (hnM T (by grind) (by grind))
          (normalized_right R T hR (by grind)) (mid_right_joint R σ hR)
      · exact normalized_glue_right m g T s (by grind) (normalized_right R s hR (by grind))
  by_cases ht:t<0
  · exact normalized_glue_left f j 0 t ht (normalized_left R σ t hR hσ (by grind))
  · by_cases he:t=0
    · rw [he]
      apply normalized_glue_joint f j 0 (normalized_left R σ 0 hR hσ (by grind)) (hnJ 0 (by grind))
      unfold j
      rw [glueCurve_left m g T 0 (by grind)]
      exact left_mid_joint R σ hR
    · exact normalized_glue_right f j 0 t (by grind) (hnJ t (by grind))

end
end R179Aronsson
