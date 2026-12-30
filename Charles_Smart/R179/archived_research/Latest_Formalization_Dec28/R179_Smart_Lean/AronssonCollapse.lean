import AronssonFlow
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]

def Rect (a b r:K) (p:K×K) : Prop :=
  cube a≤p.1 ∧ p.1≤cube b ∧ -cube r≤p.2 ∧ p.2≤cube r

def FlowInvariant {L:Type} (U:K×K→Prop) (F:K×K→L) : Prop :=
  ∀ gamma:K→K×K,∀ T:K,0<T →
    (∀ t:K,0≤t→t≤T→U (gamma t)) →
    (∀ t:K,0≤t→t≤T→
      HasD (fun s=>(gamma s).1) t ((4/3)*cbrtSigned (gamma t).1) ∧
      HasD (fun s=>(gamma s).2) t (-(4/3)*cbrtSigned (gamma t).2)) →
    F (gamma 0)=F (gamma T)

theorem arc_bounds (a b σ t:K) (ha:0≤a) (hb:0≤b) (hσ:σ=1∨σ= -1)
    (ht:0≤t) (hT:t≤hitTime b) :
    cube a≤(arc a b σ t).1 ∧ (arc a b σ t).1≤pow3half (a*a+b*b) ∧
    -cube b≤(arc a b σ t).2 ∧ (arc a b σ t).2≤cube b := by
  have he1:a*a≤a*a+(8/9)*t:=by grind
  have he2:a*a+(8/9)*t≤a*a+b*b:=by unfold hitTime at hT;grind
  have he3:0≤b*b-(8/9)*t:=by unfold hitTime at hT;grind
  have he4:b*b-(8/9)*t≤b*b:=by grind
  have hx1:=pow3half_mono (a*a) _ (sq_nonneg a) he1
  have hx2:=pow3half_mono _ _ (by have h:=sq_nonneg a;grind) he2
  have hy1:=pow3half_nonneg _ he3
  have hy2:=pow3half_mono _ _ he3 he4
  rw [pow3half_square a ha] at hx1
  rw [pow3half_square b hb] at hy2
  unfold arc arcX arcY
  change cube a≤pow3half (a*a+(8/9)*t) ∧
    pow3half (a*a+(8/9)*t)≤pow3half (a*a+b*b) ∧
    -cube b≤σ*pow3half (b*b-(8/9)*t) ∧
    σ*pow3half (b*b-(8/9)*t)≤cube b
  rcases hσ with hs|hs <;> rw [hs] <;> grind

theorem arc_gradient (a b σ t:K) (ha:0<a) (hσ:σ=1∨σ= -1)
    (ht:0≤t) (hT:t≤hitTime b) :
    HasD (fun s=>(arc a b σ s).1) t ((4/3)*cbrtSigned (arc a b σ t).1) ∧
    HasD (fun s=>(arc a b σ s).2) t (-(4/3)*cbrtSigned (arc a b σ t).2) := by
  constructor
  · exact d_arcX a t (by have h:=OrderedRing.mul_pos ha ha;grind)
  · exact d_arcY b σ t hσ (by unfold hitTime at hT;grind)

noncomputable def alongAxis (a t:K) : K×K := (arcX a t,0)
def axisTime (a b:K) : K := (9/8)*(b*b-a*a)

theorem axis_start (a:K) (ha:0≤a) : alongAxis a 0=(cube a,0) := by
  unfold alongAxis arcX
  rw [show a*a+(8/9)*0=a*a by grind,pow3half_square a ha]

theorem axis_end (a b:K) (hb:0≤b) : alongAxis a (axisTime a b)=(cube b,0) := by
  unfold alongAxis arcX axisTime
  rw [show a*a+(8/9)*(9/8*(b*b-a*a))=b*b by grind,pow3half_square b hb]

theorem axis_gradient (a t:K) (ha:0<a) (ht:0≤t) :
    HasD (fun s=>(alongAxis a s).1) t ((4/3)*cbrtSigned (alongAxis a t).1) ∧
    HasD (fun s=>(alongAxis a s).2) t (-(4/3)*cbrtSigned (alongAxis a t).2) := by
  constructor
  · exact d_arcX a t (by have h:=OrderedRing.mul_pos ha ha;grind)
  · change HasD (fun _:K=>0) t (-(4/3)*cbrtSigned 0)
    have hz:cbrtSigned (0:K)=0:=by
      have hh:=cbrtSigned_cube (0:K)
      rw [show cube (0:K)=0 by unfold cube;grind] at hh
      exact hh
    rw [hz,show -(4/3)*(0:K)=0 by grind]
    have h:=d_linear (0:K) 0 t
    have he:(fun s:K=>0*s+0)=(fun _:K=>0):=by funext s;grind
    rw [he] at h
    exact h

theorem axis_bounds (a b t:K) (ha:0≤a) (hb:0≤b) (ht:0≤t)
    (hT:t≤axisTime a b) :
    cube a≤(alongAxis a t).1 ∧ (alongAxis a t).1≤cube b := by
  have he1:a*a≤a*a+(8/9)*t:=by grind
  have he2:a*a+(8/9)*t≤b*b:=by unfold axisTime at hT;grind
  have hx1:=pow3half_mono (a*a) _ (sq_nonneg a) he1
  have hx2:=pow3half_mono _ _ (by have h:=sq_nonneg a;grind) he2
  rw [pow3half_square a ha] at hx1
  rw [pow3half_square b hb] at hx2
  exact ⟨hx1,hx2⟩

theorem axis_labels_agree {L:Type} (U:K×K→Prop) (F:K×K→L) (HF:FlowInvariant U F)
    (a b:K) (ha:0<a) (hab:a≤b)
    (HU:∀x:K,cube a≤x→x≤cube b→U (x,0)) :
    F (cube a,0)=F (cube b,0) := by
  by_cases he:a=b
  · rw [he]
  · have hsq:=sq_lt_of_between a b (by grind) (by grind)
    have hT:0<axisTime a b:=by unfold axisTime;grind
    have h:=HF (alongAxis a) (axisTime a b) hT
      (fun t ht hT=>by
        obtain ⟨h1,h2⟩:=axis_bounds a b t (by grind) (by grind) ht hT
        exact HU _ h1 h2)
      (fun t ht _=>axis_gradient a t ha ht)
    rw [axis_start a (by grind),axis_end a b (by grind)] at h
    exact h

theorem abs_cube (x:K) : ab (cube x)=cube (ab x) := by
  unfold cube
  rw [ab_mul,ab_mul]

theorem signed_abs_cube (x:K) :
    ∃b:K,0≤b∧(∃σ:K,(σ=1∨σ= -1)∧x=σ*cube b)∧cube b=ab x := by
  let b:=cbrtPos (ab x)
  have hb:=cbrtPos_spec (ab x) (ab_nonneg x)
  refine ⟨b,hb.1,?_,hb.2⟩
  by_cases hx:0≤x
  · refine ⟨1,Or.inl rfl,?_⟩
    change x=1*cube (cbrtPos (ab x))
    rw [hb.2,ab_eq_nonneg x hx]
    grind
  · refine ⟨-1,Or.inr rfl,?_⟩
    change x=(-1)*cube (cbrtPos (ab x))
    rw [hb.2,←ab_neg,ab_eq_nonneg (-x) (by grind)]
    grind

/-- Every point of the smaller rectangle follows an explicitly differentiated
    gradient arc into the positive axis segment, without exiting the larger box. -/
theorem rectangle_collapse {L:Type} (U:K×K→Prop) (F:K×K→L) (HF:FlowInvariant U F)
    (a0 a1 a2 r:K) (h0:0<a0) (h01:a0≤a1) (hr:0≤r) (h2:0≤a2)
    (hcap:a1*a1+r*r≤a2*a2)
    (HU:∀p:K×K,Rect a0 a2 r p→U p)
    (p:K×K) (hp:Rect a0 a1 r p) : F p=F (cube a0,0) := by
  have ha0C:0<cube a0:=by
    have h:=cube_lt 0 a0 (by grind) h0
    unfold cube at *
    grind
  have hpX:0≤p.1:=by unfold Rect at hp;grind
  let a:=cbrtPos p.1
  have ha:=cbrtPos_spec _ hpX
  have ha1:a≤a1:=cube_reflect_le a a1 (by grind) (by unfold Rect at hp;grind)
  have ha0:a0≤a:=cube_reflect_le a0 a ha.1 (by unfold Rect at hp;grind)
  have hcapA:a*a≤a1*a1:=by
    by_cases he:a=a1
    · grind
    · have hh:=sq_lt_of_between a a1 ha.1 (by grind)
      grind
  obtain ⟨b,hb,⟨σ,hσ,hpY⟩,hbC⟩:=signed_abs_cube p.2
  have hrC:=cube_nonneg r hr
  have hbR:b≤r:=cube_reflect_le b r hr (by
    rw [hbC]
    exact (ab_le_iff _ _ hrC).2 ⟨hp.2.2.1,hp.2.2.2⟩)
  have hbSq:b*b≤r*r:=by
    by_cases he:b=r
    · grind
    · have hh:=sq_lt_of_between b r hb (by grind)
      grind
  have hsum:a*a+b*b≤a2*a2:=by grind
  let aHit:=sqrtK (a*a+b*b)
  have haHit:=sqrt_spec (a*a+b*b) (by have h:=sq_nonneg a;have h' :=sq_nonneg b;grind)
  have hAH1:a≤aHit:=sq_le_sign a aHit haHit.1 (by have h:=sq_nonneg b;grind)
  have hAH2:aHit≤a2:=sq_le_sign aHit a2 h2 (by grind)
  have hA0:a0≤aHit:=by grind
  have haxis:F (cube a0,0)=F (cube aHit,0):=axis_labels_agree U F HF a0 aHit h0 hA0
    (fun x hx0 hxH=>HU (x,0) ⟨hx0,by have h:=cube_mono aHit a2 haHit.1 hAH2;grind,by grind,by grind⟩)
  by_cases hb0:b=0
  · have hy0:p.2=0:=by rw [hpY,hb0];unfold cube;grind
    have hax:F (cube a0,0)=F (cube a,0):=axis_labels_agree U F HF a0 a h0 ha0
      (fun x hx0 hxA=>HU (x,0) ⟨hx0,by have h:=cube_mono a aHit ha.1 hAH1;have hh:=cube_mono aHit a2 haHit.1 hAH2;grind,by grind,by grind⟩)
    have hP:p=(cube a,0):=Prod.ext (by grind) hy0
    rw [hP,←hax]
  · have hT:0<hitTime b:=by
      unfold hitTime
      have h:=OrderedRing.mul_pos (by grind:0<b) (by grind:0<b)
      grind
    have hf:=HF (arc a b σ) (hitTime b) hT
      (fun t ht htime=>by
        obtain ⟨hxMin,hxMax,hyMin,hyMax⟩:=arc_bounds a b σ t ha.1 hb hσ ht htime
        have h1:=cube_mono a0 a (by grind) ha0
        have h2':=cube_mono aHit a2 haHit.1 hAH2
        have h3:=cube_mono b r hb hbR
        change (arc a b σ t).1≤cube aHit at hxMax
        exact HU _ ⟨by grind,by grind,by grind,by grind⟩)
      (fun t ht htime=>arc_gradient a b σ t (by grind) hσ ht htime)
    rw [arc_start a b σ ha.1 hb,arc_hit a b σ] at hf
    have hP:p=(cube a,σ*cube b):=Prod.ext (by grind) hpY
    have hHit:pow3half (a*a+b*b)=cube aHit:=rfl
    rw [hP,hf,hHit,←haxis]

noncomputable def aronsson (p:K×K) : K :=
  let x:=cbrtSigned p.1
  let y:=cbrtSigned p.2
  x*x*x*x-y*y*y*y

/-- Actual planar fan coordinates collapse to a single affine line on the
    inner rectangle. No calibrated-path existence is assumed. -/
theorem rectangle_fan_line {N:Nat} (U:K×K→Prop)
    (B C:K×K→Fin N→K) (HB:FlowInvariant U B) (HC:FlowInvariant U C)
    (a0 a1 a2 r:K) (h0:0<a0) (h01:a0≤a1) (hr:0≤r) (h2:0≤a2)
    (hcap:a1*a1+r*r≤a2*a2) (HU:∀p:K×K,Rect a0 a2 r p→U p) :
    ∀p:K×K,Rect a0 a1 r p→∀i:Fin N,
      aronsson p*B p i+C p i=
        aronsson p*B (cube a0,0) i+C (cube a0,0) i := by
  intro p hp i
  rw [rectangle_collapse U B HB a0 a1 a2 r h0 h01 hr h2 hcap HU p hp,
      rectangle_collapse U C HC a0 a1 a2 r h0 h01 hr h2 hcap HU p hp]

end
end R179Aronsson
