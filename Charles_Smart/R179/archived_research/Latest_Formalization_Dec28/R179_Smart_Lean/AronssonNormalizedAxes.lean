import AronssonNormalizedCollapse
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]

theorem gradNorm_reflect (p:K×K) : gradNorm (reflectX p)=gradNorm p := by
  unfold gradNorm reflectX
  rw [cbrtSigned_neg]
  congr 2
  grind

theorem gradNorm_swap (p:K×K) : gradNorm (swapXY p)=gradNorm p := by
  unfold gradNorm swapXY
  congr 2
  grind

theorem normalizedInvariant_reflect {L:Type} (U:K×K→Prop) (F:K×K→L) (H:NormalizedInvariant U F) :
    NormalizedInvariant (fun p=>U (reflectX p)) (fun p=>F (reflectX p)) := by
  intro γ T hT hU hd
  apply H (fun t=>reflectX (γ t)) T hT hU
  intro t ht htT
  obtain ⟨h0,h1,h2⟩:=hd t ht htT
  change 0<gradNorm (reflectX (γ t)) ∧
    HasD (fun s=> -(γ s).1) t (((4/3)*cbrtSigned (-(γ t).1))/gradNorm (reflectX (γ t))) ∧
    HasD (fun s=>(γ s).2) t ((-(4/3)*cbrtSigned (γ t).2)/gradNorm (reflectX (γ t)))
  rw [gradNorm_reflect,cbrtSigned_neg]
  refine ⟨h0,?_,h2⟩
  have he:((4/3)*(-cbrtSigned (γ t).1))/gradNorm (γ t)= -(((4/3)*cbrtSigned (γ t).1)/gradNorm (γ t)):=by grind
  rw [he]
  exact d_negate _ _ _ h1

theorem normalizedInvariant_swap {L:Type} (U:K×K→Prop) (F:K×K→L) (H:NormalizedInvariant U F) :
    NormalizedInvariant (fun p=>U (swapXY p)) (fun p=>F (swapXY p)) := by
  intro γ T hT hU hd
  have h:=H (fun t=>swapXY (γ (T-t))) T hT
    (fun t ht htT=>hU (T-t) (by grind) (by grind))
    (fun t ht htT=>by
      obtain ⟨h0,h1,h2⟩:=hd (T-t) (by grind) (by grind)
      change 0<gradNorm (swapXY (γ (T-t))) ∧
        HasD (fun s=>(γ (T-s)).2) t (((4/3)*cbrtSigned (γ (T-t)).2)/gradNorm (swapXY (γ (T-t)))) ∧
        HasD (fun s=>(γ (T-s)).1) t ((-(4/3)*cbrtSigned (γ (T-t)).1)/gradNorm (swapXY (γ (T-t))))
      rw [gradNorm_swap]
      refine ⟨h0,?_,?_⟩
      · have h:=d_reverse _ T t _ h2
        have he: -((-(4/3)*cbrtSigned (γ (T-t)).2)/gradNorm (γ (T-t)))=
          ((4/3)*cbrtSigned (γ (T-t)).2)/gradNorm (γ (T-t)):=by grind
        rw [he] at h
        exact h
      · have h:=d_reverse _ T t _ h1
        have he: -(((4/3)*cbrtSigned (γ (T-t)).1)/gradNorm (γ (T-t)))=
          (-(4/3)*cbrtSigned (γ (T-t)).1)/gradNorm (γ (T-t)):=by grind
        rw [he] at h
        exact h)
  change F (swapXY (γ (T-0)))=F (swapXY (γ (T-T))) at h
  rw [show T-0=T by grind,show T-T=0 by grind] at h
  exact h.symm

theorem normalizedInvariant_transform {L:Type} (U:K×K→Prop) (F:K×K→L)
    (H:NormalizedInvariant U F) (swap neg:Bool) :
    NormalizedInvariant (fun p=>U (axisTransform swap neg p)) (fun p=>F (axisTransform swap neg p)) := by
  cases swap <;> cases neg
  · exact H
  · exact normalizedInvariant_reflect U F H
  · exact normalizedInvariant_swap U F H
  · exact normalizedInvariant_reflect (fun p=>U (swapXY p)) (fun p=>F (swapXY p)) (normalizedInvariant_swap U F H)

theorem normalized_axis_neighborhood_constancy {L:Type} (U:K×K→Prop) (F:K×K→L)
    (HO:BoxOpen U) (HF:NormalizedInvariant U F) (swap neg:Bool)
    (J:K→Prop) (HJ:PositiveOpenInterval J)
    (HU:∀x:K,J x→U (axisTransform swap neg (x,0))) (xref:K) (href:J xref) :
    ∀x:K,J x→∃η:K,0<η∧∀p:K×K,ab (p.1-x)<η→ab p.2<η→
      U (axisTransform swap neg p) ∧
      F (axisTransform swap neg p)=F (axisTransform swap neg (xref,0)) :=
  normalized_positive_axis_neighborhood (fun p=>U (axisTransform swap neg p))
    (fun p=>F (axisTransform swap neg p)) (boxOpen_transform U HO swap neg)
    (normalizedInvariant_transform U F HF swap neg) J HJ HU xref href

theorem normalized_transformed_interval_interior {L:Type} (U:K×K→Prop) (F:K×K→L)
    (HO:BoxOpen U) (HF:NormalizedInvariant U F) (swap neg:Bool)
    (J:K→Prop) (HJ:PositiveOpenInterval J)
    (HU:∀x:K,J x→U (axisTransform swap neg (x,0))) (xref:K) (href:J xref)
    (x:K) (hx:J x) :
    BoxInterior (fun p=>U p∧F p=F (axisTransform swap neg (xref,0)))
      (axisTransform swap neg (x,0)) := by
  obtain ⟨η,hη,H⟩:=normalized_axis_neighborhood_constancy U F HO HF swap neg J HJ HU xref href x hx
  refine ⟨η,hη,?_⟩
  intro q hq
  let p:=axisInverse swap neg q
  have hp:=axisTransform_inverse swap neg q
  have hBox:InBox (x,0) p η:=(transform_box swap neg (x,0) p η).1 (by rw [hp];exact hq)
  have h1:ab (p.1-x)<η:=hBox.1
  have h2:ab p.2<η:=by have he:=hBox.2;rw [show p.2-0=p.2 by grind] at he;exact he
  have h:=H p h1 h2
  rw [hp] at h
  exact h

/-- Literal open set containing the whole nonzero axis interval, not merely
    pointwise arc reachability. The labels are constant there and the actual
    fan has image contained in the corresponding affine line. -/
theorem all_axes_open_fan_collapse_normalized {N:Nat} (U:K×K→Prop) (B C:K×K→Fin N→K)
    (HO:EuclideanOpen U) (HB:NormalizedInvariant U B) (HC:NormalizedInvariant U C)
    (swap neg:Bool) (J:K→Prop) (HJ:PositiveOpenInterval J)
    (HU:∀x:K,J x→U (axisTransform swap neg (x,0))) (xref:K) (href:J xref) :
    ∃W:K×K→Prop,EuclideanOpen W∧
      (∀x:K,J x→W (axisTransform swap neg (x,0)))∧
      (∀p:K×K,W p→U p∧B p=B (axisTransform swap neg (xref,0))∧
        C p=C (axisTransform swap neg (xref,0))∧
        ∀i:Fin N,aronsson p*B p i+C p i=
          aronsson p*B (axisTransform swap neg (xref,0)) i+
          C (axisTransform swap neg (xref,0)) i) := by
  let F:K×K→(Fin N→K)×(Fin N→K):=fun p=>(B p,C p)
  have HF:NormalizedInvariant U F:=by
    intro γ T hT hU hd
    exact Prod.ext (HB γ T hT hU hd) (HC γ T hT hU hd)
  let P:K×K→Prop:=fun p=>U p∧F p=F (axisTransform swap neg (xref,0))
  refine ⟨BoxInterior P,(euclideanOpen_iff_boxOpen _).2 (box_interior_open P),?_,?_⟩
  · intro x hx
    exact normalized_transformed_interval_interior U F ((euclideanOpen_iff_boxOpen U).1 HO) HF swap neg J HJ HU xref href x hx
  · intro p hp
    have h:=box_interior_subset P p hp
    have hU:U p:=h.1
    have hB:B p=B (axisTransform swap neg (xref,0)):=congrArg Prod.fst h.2
    have hC:C p=C (axisTransform swap neg (xref,0)):=congrArg Prod.snd h.2
    exact ⟨hU,hB,hC,fun i=>by rw [hB,hC]⟩

end
end R179Aronsson
