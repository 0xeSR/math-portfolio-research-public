import AronssonGradient
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]

def BoxOpen (U:K×K→Prop) : Prop :=
  ∀p:K×K,U p→∃δ:K,0<δ∧∀q:K×K,ab (q.1-p.1)<δ→ab (q.2-p.2)<δ→U q

def PositiveOpenInterval (J:K→Prop) : Prop :=
  (∀x:K,J x→0<x) ∧
  (∀x:K,J x→∃δ:K,0<δ∧∀y:K,ab (y-x)<δ→J y) ∧
  (∀x y z:K,J x→J y→x≤z→z≤y→J z)

theorem ab_bounds_lt (x δ:K) (hx:-δ<x) (hy:x<δ) : ab x<δ := by
  have hd:0<δ:=by grind
  exact ab_small x δ hd hx hy

theorem cbrtPos_positive (x:K) (hx:0<x) : 0<cbrtPos x := by
  have h:=cbrtPos_spec x (by grind)
  by_cases he:cbrtPos x=0
  · rw [he] at h
    unfold cube at h
    grind
  · grind

theorem cbrtPos_mono (x y:K) (hx:0≤x) (hxy:x≤y) :
    cbrtPos x≤cbrtPos y := by
  have ha:=cbrtPos_spec x hx
  have hb:=cbrtPos_spec y (by grind)
  exact cube_reflect_le _ _ hb.1 (by rw [ha.2,hb.2];exact hxy)

theorem axis_interval_constancy {L:Type} (U:K×K→Prop) (F:K×K→L)
    (HF:FlowInvariant U F) (J:K→Prop) (HJ:PositiveOpenInterval J)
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
    have h:=axis_labels_agree U F HF a b hap hab
      (fun z hz1 hz2=>HU z (HJ.2.2 x y z hx hy (by grind) (by grind)))
    rw [ha.2,hb.2] at h
    exact h
  · have hba:=cbrtPos_mono y x (by grind) (by grind)
    have h:=axis_labels_agree U F HF b a hbp hba
      (fun z hz1 hz2=>HU z (HJ.2.2 y x z hy hx (by grind) (by grind)))
    rw [ha.2,hb.2] at h
    exact h.symm

/-- Every positive-axis interval in an open box domain has a genuine
    open neighborhood on which every flow-invariant label is constant. -/
theorem positive_axis_neighborhood {L:Type} (U:K×K→Prop) (F:K×K→L)
    (HO:BoxOpen U) (HF:FlowInvariant U F) (J:K→Prop) (HJ:PositiveOpenInterval J)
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
  have hconst:=rectangle_collapse U F HF a0 a1 a2 r ha0 ha01
    (by grind) h2.1 hcap hU p hRect
  have hx0:J (x-d):=hint _ (ab_bounds_lt _ _ (by grind) (by grind))
  have haxis:=axis_interval_constancy U F HF J HJ HU (x-d) xref hx0 href
  rw [h0.2] at hconst
  exact ⟨hU p hRect2,hconst.trans haxis⟩

theorem positive_axis_fan_line {N:Nat} (U:K×K→Prop)
    (B C:K×K→Fin N→K) (HO:BoxOpen U)
    (HB:FlowInvariant U B) (HC:FlowInvariant U C)
    (J:K→Prop) (HJ:PositiveOpenInterval J) (HU:∀x:K,J x→U (x,0))
    (xref:K) (href:J xref) :
    ∀x:K,J x→∃η:K,0<η∧∀p:K×K,ab (p.1-x)<η→ab p.2<η→
      U p∧∀i:Fin N,aronsson p*B p i+C p i=
        aronsson p*B (xref,0) i+C (xref,0) i := by
  intro x hx
  obtain ⟨ηB,hB,PB⟩:=positive_axis_neighborhood U B HO HB J HJ HU xref href x hx
  obtain ⟨ηC,hC,PC⟩:=positive_axis_neighborhood U C HO HC J HJ HU xref href x hx
  obtain ⟨η,hη,hηB,hηC⟩:=minpos ηB ηC hB hC
  refine ⟨η,hη,?_⟩
  intro p hx1 hy1
  have h1:=PB p (by grind) (by grind)
  have h2:=PC p (by grind) (by grind)
  exact ⟨h1.1,fun i=>by rw [h1.2,h2.2]⟩

end
end R179Aronsson
