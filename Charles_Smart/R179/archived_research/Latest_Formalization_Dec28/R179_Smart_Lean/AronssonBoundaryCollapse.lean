import AronssonBoundaryInvariant
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
theorem boundary_rectangle_collapse {L:Type} (U:K×K→Prop) (F:K×K→L) (HO:BoxOpen U) (HB:BoxBounded U) (HF:BoundaryInvariant U F)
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
  have haxis:F (cube a0,0)=F (cube aHit,0):=boundary_axis_label U F HO HB HF a0 aHit h0 hA0
    (fun x hx0 hxH=>HU (x,0) ⟨hx0,by have h:=cube_mono aHit a2 haHit.1 hAH2;grind,by grind,by grind⟩)
  by_cases hb0:b=0
  · have hy0:p.2=0:=by rw [hpY,hb0];unfold cube;grind
    have hax:F (cube a0,0)=F (cube a,0):=boundary_axis_label U F HO HB HF a0 a h0 ha0
      (fun x hx0 hxA=>HU (x,0) ⟨hx0,by have h:=cube_mono a aHit ha.1 hAH1;have hh:=cube_mono aHit a2 haHit.1 hAH2;grind,by grind,by grind⟩)
    have hP:p=(cube a,0):=Prod.ext (by grind) hy0
    rw [hP,←hax]
  · have hf:=arc_boundary_label U F HO HB HF a b σ (by grind) (by grind) hσ
      (fun t ht htime=>by
        obtain ⟨hxMin,hxMax,hyMin,hyMax⟩:=arc_bounds a b σ t ha.1 hb hσ ht htime
        have h1:=cube_mono a0 a (by grind) ha0
        have h2':=cube_mono aHit a2 haHit.1 hAH2
        have h3:=cube_mono b r hb hbR
        change (arc a b σ t).1≤cube aHit at hxMax
        exact HU _ ⟨by grind,by grind,by grind,by grind⟩)
    rw [arc_start a b σ ha.1 hb,arc_hit a b σ] at hf
    have hP:p=(cube a,σ*cube b):=Prod.ext (by grind) hpY
    have hHit:pow3half (a*a+b*b)=cube aHit:=rfl
    rw [hP,hf,hHit,←haxis]

theorem boundary_axis_interval_constancy {L:Type} (U:K×K→Prop) (F:K×K→L)
    (HO:BoxOpen U) (HB:BoxBounded U) (HF:BoundaryInvariant U F) (J:K→Prop) (HJ:PositiveOpenInterval J)
    (HU:∀x:K,J x→U (x,0)) (x y:K) (hx:J x) (hy:J y) :
    F (x,0)=F (y,0) := by
  have hxp:=HJ.1 x hx
  have hyp:=HJ.1 y hy
  let a:=cbrtPos x
  let b:=cbrtPos y
  have ha:=cbrtPos_spec x (by grind)
  have hb:=cbrtPos_spec y (by grind)
  have hap:=cbrtPos_positive x hxp
  have hbp:=cbrtPos_positive y hyp
  by_cases hxy:x≤y
  · have hab:=cbrtPos_mono x y (by grind) hxy
    have h:=boundary_axis_label U F HO HB HF a b hap hab
      (fun z hz1 hz2=>HU z (HJ.2.2 x y z hx hy (by grind) (by grind)))
    rw [ha.2,hb.2] at h
    exact h
  · have hba:=cbrtPos_mono y x (by grind) (by grind)
    have h:=boundary_axis_label U F HO HB HF b a hbp hba
      (fun z hz1 hz2=>HU z (HJ.2.2 y x z hy hx (by grind) (by grind)))
    rw [ha.2,hb.2] at h
    exact h.symm

/-- Every positive-axis interval in an open box domain has a genuine
    open neighborhood on which every flow-invariant label is constant. -/
theorem boundary_positive_axis_neighborhood {L:Type} (U:K×K→Prop) (F:K×K→L)
    (HO:BoxOpen U) (HB:BoxBounded U) (HF:BoundaryInvariant U F) (J:K→Prop) (HJ:PositiveOpenInterval J)
    (HU:∀x:K,J x→U (x,0)) (xref:K) (href:J xref) :
    ∀x:K,J x→∃η:K,0<η∧∀p:K×K,ab (p.1-x)<η→ab p.2<η→
      U p ∧ F p=F (xref,0) := by
  intro x hx
  have hxp:=HJ.1 x hx
  obtain ⟨δ,hδ,hbox⟩:=HO (x,0) (HU x hx)
  obtain ⟨ρ,hρ,hint⟩:=HJ.2.1 x hx
  obtain ⟨d1,hd1,hdδ,hdρ⟩:=minpos (δ/4) (ρ/4)
    (positive_div _ _ hδ (by grind)) (positive_div _ _ hρ (by grind))
  obtain ⟨d,hd,hdd1,hdx⟩:=minpos d1 (x/4) hd1
    (positive_div _ _ hxp (by grind))
  let a0:=cbrtPos (x-d)
  let a1:=cbrtPos (x+d)
  let a2:=cbrtPos (x+2*d)
  have h0:=cbrtPos_spec (x-d) (by grind)
  have h1:=cbrtPos_spec (x+d) (by grind)
  have h2:=cbrtPos_spec (x+2*d) (by grind)
  have ha0:0<a0:=cbrtPos_positive (x-d) (by grind)
  have ha01:a0≤a1:=cbrtPos_mono _ _ (by grind) (by grind)
  have ha12:a1<a2:=by
    by_cases he:a1<a2
    · exact he
    · have hm:=cube_mono a2 a1 h2.1 (by grind)
      grind
  have hg:0<a2*a2-a1*a1:=by
    have hs:=sq_lt_of_between a1 a2 h1.1 ha12
    grind
  obtain ⟨r0,hr0,hr01,hr0g⟩:=minpos (1:K) (a2*a2-a1*a1) (by grind) hg
  obtain ⟨r,hr,hr01',hrδ⟩:=minpos r0 (δ/2) hr0
    (positive_div _ _ hδ (by grind))
  have hr1:r≤1:=by grind
  have hrr:=OrderedRing.mul_le_mul_of_nonneg_right hr1 (by grind:0≤r)
  have hrrr:=OrderedRing.mul_le_mul_of_nonneg_right hr1 (sq_nonneg r)
  have hcap:a1*a1+r*r≤a2*a2:=by grind
  have hrC:0<cube r:=by
    have hh:=cube_lt 0 r (by grind) hr
    unfold cube at hh ⊢
    grind
  have hrCδ:cube r<δ:=by unfold cube;grind
  have hU:∀p:K×K,Rect a0 a2 r p→U p:=by
    intro p hp
    have h1':x-d≤p.1:=by unfold Rect at hp;grind
    have h2':p.1≤x+2*d:=by unfold Rect at hp;grind
    have h3':-cube r≤p.2:=hp.2.2.1
    have h4':p.2≤cube r:=hp.2.2.2
    apply hbox
    · change ab (p.1-x)<δ
      exact ab_bounds_lt _ _ (by grind) (by grind)
    · change ab (p.2-0)<δ
      exact ab_bounds_lt _ _ (by grind) (by grind)
  obtain ⟨η,hη,hηd,hηr⟩:=minpos d (cube r) hd hrC
  refine ⟨η,hη,?_⟩
  intro p hp1 hp2
  have hpb1:=ab_from_small _ _ hη hp1
  have hpb2:=ab_from_small _ _ hη hp2
  have hRect:Rect a0 a1 r p:=by unfold Rect;grind
  have hRect2:Rect a0 a2 r p:=by
    have hm:=cube_mono a1 a2 h1.1 (by grind)
    unfold Rect at *;grind
  have hconst:=boundary_rectangle_collapse U F HO HB HF a0 a1 a2 r ha0 ha01
    (by grind) h2.1 hcap hU p hRect
  have hx0:J (x-d):=hint _ (ab_bounds_lt _ _ (by grind) (by grind))
  have haxis:=boundary_axis_interval_constancy U F HO HB HF J HJ HU (x-d) xref hx0 href
  rw [h0.2] at hconst
  exact ⟨hU p hRect2,hconst.trans haxis⟩


end
end R179Aronsson
