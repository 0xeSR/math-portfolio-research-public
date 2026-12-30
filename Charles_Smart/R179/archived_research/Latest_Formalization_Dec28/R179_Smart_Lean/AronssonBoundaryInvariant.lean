import AronssonBoundary
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]

def BoundaryInvariant {L:Type} (U:K×K→Prop) (F:K×K→L) : Prop :=
  ∀γ:K→K×K,∀a c b:K,a<c→c<b→
    BoxBoundary U (γ a)→BoxBoundary U (γ b)→
    (∀t:K,a<t→t<b→U (γ t))→
    (∀t:K,a<t→t<b→NormalizedAt γ t)→
    (∀s t:K,a<s→s≤t→t≤c→gradNorm (γ t)≤gradNorm (γ s))→
    (∀s t:K,c≤s→s≤t→t<b→gradNorm (γ s)≤gradNorm (γ t))→
    ∀s t:K,a<s→s<b→a<t→t<b→F (γ s)=F (γ t)

theorem boundary_global_label {L:Type} (U:K×K→Prop) (F:K×K→L)
    (HO:BoxOpen U) (HB:BoxBounded U) (HF:BoundaryInvariant U F)
    (R σ s t c:K) (hR:0<R) (hσ:σ=1∨σ= -1)
    (hsc:s≤c) (hct:c≤t) (hc0:0≤c) (hcT:c≤fullTime R)
    (HU:∀v:K,s≤v→v≤t→U (globalCurve R σ v)) :
    F (globalCurve R σ s)=F (globalCurve R σ t) := by
  let γ:=globalCurve R σ
  have hC:=normalized_curve_continuous γ (fun v=>globalCurve_normalized R σ v hR hσ)
  obtain ⟨⟨a,has,hUa⟩,⟨b,htb,hUb⟩⟩:=globalCurve_outside_both U HB R σ s t hR hσ
  have hUs:=HU s (by grind) (by grind)
  have hUt:=HU t (by grind) (by grind)
  obtain ⟨l,hls,hBl,hL⟩:=first_backward_boundary U HO γ hC s a has hUs hUa
  obtain ⟨r,htr,hBr,hR'⟩:=first_forward_boundary U HO γ hC t b htb hUt hUb
  have hA:∀v:K,l<v→v<r→U (γ v):=by
    intro v hl hr
    by_cases hs:v≤s
    · exact hL v hl hs
    · by_cases ht:v≤t
      · exact HU v (by grind) ht
      · exact hR' v (by grind) hr
  have hM:=norm_global_away R σ c hR hσ hc0 hcT
  exact HF γ l c r (by grind) (by grind) hBl hBr hA
    (fun v _ _=>globalCurve_normalized R σ v hR hσ)
    (fun x y _ hxy hyc=>hM.1 x y hxy hyc)
    (fun x y hcx hxy _=>hM.2 x y hcx hxy)
    s t hls (by grind) (by grind) htr

theorem arc_boundary_label {L:Type} (U:K×K→Prop) (F:K×K→L)
    (HO:BoxOpen U) (HB:BoxBounded U) (HF:BoundaryInvariant U F)
    (a b σ:K) (ha:0<a) (hb:0<b) (hσ:σ=1∨σ= -1)
    (HU:∀t:K,0≤t→t≤hitTime b→U (arc a b σ t)) :
    F (arc a b σ 0)=F (arc a b σ (hitTime b)) := by
  let R:=sqrtK (a*a+b*b)
  let c:=arcSpeed 0 R
  let s:=c*hitTime a
  let t:=c*(hitTime a+hitTime b)
  have hR:0<R:=sqrt_positive _ (by have h:=OrderedRing.mul_pos ha ha;have hh:=sq_nonneg b;grind)
  have hRs:R*R=a*a+b*b:=(sqrt_spec _ (by have h:=sq_nonneg a;have hh:=sq_nonneg b;grind)).2
  have hc:0<c:=by unfold c;rw [arcSpeed_zero_left R (by grind)];exact OrderedRing.mul_pos (by grind) hR
  have hci:=positive_inv c hc
  have hta:0<hitTime a:=by unfold hitTime;have h:=OrderedRing.mul_pos ha ha;grind
  have htb:0<hitTime b:=by unfold hitTime;have h:=OrderedRing.mul_pos hb hb;grind
  have hs:0≤s:=OrderedRing.mul_nonneg (by grind) (by grind)
  have hst:s≤t:=by
    unfold s t
    exact OrderedRing.mul_le_mul_of_nonneg_left (by grind) (by grind)
  have htT:t=fullTime R:=by
    unfold t fullTime
    have he:hitTime a+hitTime b=hitTime R:=by unfold hitTime;grind
    rw [he]
  have h:=boundary_global_label U F HO HB HF R σ s t s hR hσ
    (by grind) hst hs (by grind)
    (fun v hvs hvt=>by
      let u:=v/c-hitTime a
      have h1:=OrderedRing.mul_le_mul_of_nonneg_right hvs (by grind:0≤c⁻¹)
      have h2:=OrderedRing.mul_le_mul_of_nonneg_right hvt (by grind:0≤c⁻¹)
      unfold s at h1;unfold t at h2
      rw [show (c*hitTime a)*c⁻¹=hitTime a by grind] at h1
      rw [show (c*(hitTime a+hitTime b))*c⁻¹=hitTime a+hitTime b by grind] at h2
      have hu:0≤u:=by unfold u;grind
      have huT:u≤hitTime b:=by unfold u;grind
      have hEq:v=c*(hitTime a+u):=by unfold u;grind
      rw [hEq]
      exact (globalCurve_contains_arc a b σ u ha (by grind) hu huT).symm ▸ HU u hu huT)
  have hsE:globalCurve R σ s=arc a b σ 0:=by
    unfold s
    have hh:=globalCurve_contains_arc a b σ 0 ha (by grind) (by grind) (by grind)
    change globalCurve R σ (c*(hitTime a+0))=arc a b σ 0 at hh
    rw [show hitTime a+0=hitTime a by grind] at hh
    exact hh
  have htE:globalCurve R σ t=arc a b σ (hitTime b):=
    globalCurve_contains_arc a b σ (hitTime b) ha (by grind) (by grind) (by grind)
  rw [hsE,htE] at h
  exact h

theorem boundary_axis_label {L:Type} (U:K×K→Prop) (F:K×K→L)
    (HO:BoxOpen U) (HB:BoxBounded U) (HF:BoundaryInvariant U F)
    (a b:K) (ha:0<a) (hab:a≤b)
    (HU:∀x:K,cube a≤x→x≤cube b→U (x,0)) :
    F (cube a,0)=F (cube b,0) := by
  let s:=fullTime a
  let t:=fullTime a+cube b-cube a
  have hT:=fullTime_positive a ha
  have hC:=cube_mono a b (by grind) hab
  have hst:s≤t:=by unfold s t;grind
  have h:=boundary_global_label U F HO HB HF a 1 s t s ha (Or.inl rfl)
    (by grind) hst (by grind) (by grind)
    (fun v hvs hvt=>by
      have hx:cube a≤cube a+v-fullTime a:=by unfold s at hvs;grind
      have he:=globalCurve_contains_axis a (cube a+v-fullTime a) 1 ha hx
      have hv:fullTime a+(cube a+v-fullTime a)-cube a=v:=by grind
      rw [hv] at he
      rw [he]
      exact HU _ hx (by unfold t at hvt;grind))
  have hs:globalCurve a 1 s=(cube a,0):=by
    have h:=globalCurve_contains_axis a (cube a) 1 ha (by grind)
    rw [show fullTime a+cube a-cube a=s by unfold s;grind] at h
    exact h
  have ht:globalCurve a 1 t=(cube b,0):=globalCurve_contains_axis a _ 1 ha hC
  rw [hs,ht] at h
  exact h

end
end R179Aronsson
