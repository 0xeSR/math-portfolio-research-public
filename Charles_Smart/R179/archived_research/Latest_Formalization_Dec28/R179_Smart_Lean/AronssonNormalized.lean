import AronssonOpenSet
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]

noncomputable def gradNorm (p:K×K) : K :=
  (4/3)*sqrtK (cbrtSigned p.1*cbrtSigned p.1+cbrtSigned p.2*cbrtSigned p.2)

def NormalizedInvariant {L:Type} (U:K×K→Prop) (F:K×K→L) : Prop :=
  ∀ gamma:K→K×K,∀ T:K,0<T →
    (∀t:K,0≤t→t≤T→U (gamma t)) →
    (∀t:K,0≤t→t≤T→0<gradNorm (gamma t)∧
      HasD (fun s=>(gamma s).1) t (((4/3)*cbrtSigned (gamma t).1)/gradNorm (gamma t)) ∧
      HasD (fun s=>(gamma s).2) t ((-(4/3)*cbrtSigned (gamma t).2)/gradNorm (gamma t))) →
    F (gamma 0)=F (gamma T)

theorem gradNorm_euclidean (p:K×K) :
    gradNorm p=sqrtK (((4/3)*cbrtSigned p.1)*((4/3)*cbrtSigned p.1)+
      (-(4/3)*cbrtSigned p.2)*(-(4/3)*cbrtSigned p.2)) := by
  let x:=cbrtSigned p.1
  let y:=cbrtSigned p.2
  have hX:=sq_nonneg x
  have hY:=sq_nonneg y
  have hxy:=sqrt_spec (x*x+y*y) (by grind)
  have h0:0≤(4/3)*sqrtK (x*x+y*y):=OrderedRing.mul_nonneg (by grind) hxy.1
  have h1:=sqrt_spec (((4/3)*x)*((4/3)*x)+(-(4/3)*y)*(-(4/3)*y))
    (by have h:=sq_nonneg ((4/3)*x);have h' :=sq_nonneg (-(4/3)*y);grind)
  apply root_unique _ _ h0 h1.1
  change ((4/3)*sqrtK (x*x+y*y))*((4/3)*sqrtK (x*x+y*y))=
    sqrtK (((4/3)*x)*((4/3)*x)+(-(4/3)*y)*(-(4/3)*y))*
    sqrtK (((4/3)*x)*((4/3)*x)+(-(4/3)*y)*(-(4/3)*y))
  rw [h1.2,show ((4/3)*sqrtK (x*x+y*y))*((4/3)*sqrtK (x*x+y*y))=(16/9)*(sqrtK (x*x+y*y)*sqrtK (x*x+y*y)) by grind,hxy.2]
  grind

noncomputable def arcSpeed (a b:K) : K := (4/3)*sqrtK (a*a+b*b)

theorem arcSpeed_positive (a b:K) (ha:0<a) : 0<arcSpeed a b := by
  have h1:=OrderedRing.mul_pos ha ha
  have h2:=sq_nonneg b
  exact OrderedRing.mul_pos (by grind) (sqrt_positive _ (by grind))

theorem arc_norm_constant (a b σ t:K) (hσ:σ=1∨σ= -1) (ht:0≤t)
    (hT:t≤hitTime b) : gradNorm (arc a b σ t)=arcSpeed a b := by
  let X:=a*a+(8/9)*t
  let Y:=b*b-(8/9)*t
  have hX:0≤X:=by unfold X;have h:=sq_nonneg a;grind
  have hY:0≤Y:=by unfold Y;unfold hitTime at hT;grind
  have hx:=sqrt_spec X hX
  have hy:=sqrt_spec Y hY
  have h1:cbrtSigned (arc a b σ t).1=sqrtK X:=cbrtSigned_cube _
  have h2:cbrtSigned (arc a b σ t).2=σ*sqrtK Y:=by
    change cbrtSigned (σ*cube (sqrtK Y))=_
    rw [←signed_cube σ _ hσ,cbrtSigned_cube]
  have hs:σ*σ=1:=by rcases hσ with he|he <;> rw [he] <;> grind
  unfold gradNorm arcSpeed
  rw [h1,h2]
  have hE:sqrtK X*sqrtK X+(σ*sqrtK Y)*(σ*sqrtK Y)=a*a+b*b:=by
    rw [show (σ*sqrtK Y)*(σ*sqrtK Y)=(σ*σ)*(sqrtK Y*sqrtK Y) by grind,hs,hx.2,hy.2]
    unfold X Y
    grind
  rw [hE]

theorem d_scale_time (f:K→K) (s c d:K) (H:HasD f (s/c) d) :
    HasD (fun t=>f (t/c)) s (d/c) := by
  have he:c⁻¹*s+0=s/c:=by grind
  rw [←he] at H
  have h:=d_comp f (fun t:K=>c⁻¹*t+0) s d c⁻¹ H (d_linear c⁻¹ 0 s)
  have hF:(fun t:K=>f (c⁻¹*t+0))=(fun t=>f (t/c)):=by
    funext t
    congr 1
    grind
  rw [hF,show d*c⁻¹=d/c by grind] at h
  exact h

theorem arc_normalized_label {L:Type} (U:K×K→Prop) (F:K×K→L)
    (HF:NormalizedInvariant U F) (a b σ:K) (ha:0<a) (hb:0<b)
    (hσ:σ=1∨σ= -1)
    (HU:∀t:K,0≤t→t≤hitTime b→U (arc a b σ t)) :
    F (arc a b σ 0)=F (arc a b σ (hitTime b)) := by
  let c:=arcSpeed a b
  let T:=c*hitTime b
  have hc:0<c:=arcSpeed_positive a b ha
  have hcb:=positive_inv c hc
  have hbT:0<hitTime b:=by unfold hitTime;have h:=OrderedRing.mul_pos hb hb;grind
  have hT:0<T:=OrderedRing.mul_pos hc hbT
  have htC:T/c=hitTime b:=by unfold T;grind
  have hTime:∀s:K,0≤s→s≤T→0≤s/c∧s/c≤hitTime b:=by
    intro s hs hT'
    have h1:=OrderedRing.mul_nonneg hs (by grind:0≤c⁻¹)
    have h2:=OrderedRing.mul_le_mul_of_nonneg_right hT' (by grind:0≤c⁻¹)
    grind
  have h:=HF (fun s=>arc a b σ (s/c)) T hT
    (fun s hs hT'=>HU (s/c) (hTime s hs hT').1 (hTime s hs hT').2)
    (fun s hs hT'=>by
      have hBounds:=hTime s hs hT'
      have hNorm:=arc_norm_constant a b σ (s/c) hσ hBounds.1 hBounds.2
      obtain ⟨hx,hy⟩:=arc_gradient a b σ (s/c) ha hσ hBounds.1 hBounds.2
      change 0<gradNorm (arc a b σ (s/c)) ∧
        HasD (fun t=>(arc a b σ (t/c)).1) s (((4/3)*cbrtSigned (arc a b σ (s/c)).1)/gradNorm (arc a b σ (s/c))) ∧
        HasD (fun t=>(arc a b σ (t/c)).2) s ((-(4/3)*cbrtSigned (arc a b σ (s/c)).2)/gradNorm (arc a b σ (s/c)))
      rw [hNorm]
      exact ⟨hc,d_scale_time _ s c _ hx,d_scale_time _ s c _ hy⟩)
  change F (arc a b σ (0/c))=F (arc a b σ (T/c)) at h
  rw [show (0:K)/c=0 by grind,htC] at h
  exact h

theorem normalized_axis_label {L:Type} (U:K×K→Prop) (F:K×K→L)
    (HF:NormalizedInvariant U F) (a b:K) (ha:0<a) (hab:a≤b)
    (HU:∀x:K,cube a≤x→x≤cube b→U (x,0)) :
    F (cube a,0)=F (cube b,0) := by
  by_cases he:a=b
  · rw [he]
  · let T:=cube b-cube a
    have hT:0<T:=by have h:=cube_lt a b (by grind) (by grind);unfold T;grind
    let gamma:K→K×K:=fun t=>(cube a+t,0)
    have h:=HF gamma T hT
      (fun t ht htT=>HU (cube a+t) (by grind) (by unfold T at htT;grind))
      (fun t ht _=>by
        have hapos:0<cube a:=by have h:=cube_lt 0 a (by grind) ha;unfold cube at *;grind
        have hp:0<cube a+t:=by grind
        let r:=cbrtSigned (cube a+t)
        have hr:0<r:=cbrtSigned_positive _ hp
        have he:gradNorm (gamma t)=(4/3)*r:=by
          unfold gradNorm gamma
          rw [cbrtSigned_zero]
          change (4/3)*sqrtK (r*r+0*0)=(4/3)*r
          rw [show r*r+(0:K)*0=r*r by grind,sqrt_square r (by grind)]
        have hNorm:0<(4/3)*r:=OrderedRing.mul_pos (by grind) hr
        rw [he]
        refine ⟨hNorm,?_,?_⟩
        · change HasD (fun s=>cube a+s) t (((4/3)*r)/((4/3)*r))
          have hD:=d_linear (1:K) (cube a) t
          have hEq:(fun s:K=>1*s+cube a)=(fun s=>cube a+s):=by funext s;grind
          rw [hEq] at hD
          rw [show ((4/3)*r)/((4/3)*r)=1 by grind]
          exact hD
        · change HasD (fun _:K=>0) t ((-(4/3)*cbrtSigned 0)/((4/3)*r))
          rw [cbrtSigned_zero,show (-(4/3)*(0:K))/((4/3)*r)=0 by grind]
          have hD:=d_linear (0:K) 0 t
          have hEq:(fun s:K=>0*s+0)=(fun _=>0):=by funext s;grind
          rw [hEq] at hD
          exact hD)
    change F (cube a+0,0)=F (cube a+T,0) at h
    rw [show cube a+0=cube a by grind,show cube a+T=cube b by unfold T;grind] at h
    exact h

end
end R179Aronsson
