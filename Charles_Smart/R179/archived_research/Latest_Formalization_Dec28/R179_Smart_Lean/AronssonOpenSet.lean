import AronssonAnalytic
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]

def InBox (p q:K×K) (δ:K) : Prop := ab (q.1-p.1)<δ ∧ ab (q.2-p.2)<δ

def axisInverse (swap neg:Bool) (p:K×K) : K×K :=
  let q:=if swap then swapXY p else p
  if neg then reflectX q else q

theorem axisTransform_inverse (swap neg:Bool) (p:K×K) :
    axisTransform swap neg (axisInverse swap neg p)=p := by
  cases swap <;> cases neg <;> unfold axisTransform axisInverse reflectX swapXY <;> simp <;> apply Prod.ext <;> grind

theorem reflect_box (p q:K×K) (δ:K) :
    InBox (reflectX p) (reflectX q) δ ↔ InBox p q δ := by
  unfold InBox reflectX
  change (ab (-q.1-(-p.1))<δ ∧ ab (q.2-p.2)<δ) ↔ _
  rw [show -q.1-(-p.1)= -(q.1-p.1) by grind,ab_neg]

theorem swap_box (p q:K×K) (δ:K) :
    InBox (swapXY p) (swapXY q) δ ↔ InBox p q δ := by
  unfold InBox swapXY
  grind

theorem transform_box (swap neg:Bool) (p q:K×K) (δ:K) :
    InBox (axisTransform swap neg p) (axisTransform swap neg q) δ ↔ InBox p q δ := by
  cases swap <;> cases neg
  · exact Iff.rfl
  · exact reflect_box p q δ
  · exact swap_box p q δ
  · exact (swap_box (reflectX p) (reflectX q) δ).trans (reflect_box p q δ)

def BoxInterior (P:K×K→Prop) (p:K×K) : Prop :=
  ∃δ:K,0<δ∧∀q:K×K,InBox p q δ→P q

theorem box_interior_subset (P:K×K→Prop) (p:K×K) (h:BoxInterior P p) : P p := by
  obtain ⟨δ,hδ,H⟩:=h
  apply H p
  unfold InBox
  have he:ab (0:K)=0:=ab_eq_nonneg 0 (by grind)
  rw [show p.1-p.1=0 by grind,show p.2-p.2=0 by grind,he]
  exact ⟨hδ,hδ⟩

theorem box_interior_open (P:K×K→Prop) : BoxOpen (BoxInterior P) := by
  intro p hp
  obtain ⟨δ,hδ,H⟩:=hp
  have hδ2:0<δ/2:=positive_div _ _ hδ (by grind)
  refine ⟨δ/2,hδ2,?_⟩
  intro q hx hy
  refine ⟨δ/2,hδ2,?_⟩
  intro r hr
  apply H r
  have h1:=ab_add (r.1-q.1) (q.1-p.1)
  have h2:=ab_add (r.2-q.2) (q.2-p.2)
  rw [show r.1-q.1+(q.1-p.1)=r.1-p.1 by grind] at h1
  rw [show r.2-q.2+(q.2-p.2)=r.2-p.2 by grind] at h2
  unfold InBox at *
  grind

theorem transformed_interval_interior {L:Type} (U:K×K→Prop) (F:K×K→L)
    (HO:BoxOpen U) (HF:FlowInvariant U F) (swap neg:Bool)
    (J:K→Prop) (HJ:PositiveOpenInterval J)
    (HU:∀x:K,J x→U (axisTransform swap neg (x,0))) (xref:K) (href:J xref)
    (x:K) (hx:J x) :
    BoxInterior (fun p=>U p∧F p=F (axisTransform swap neg (xref,0)))
      (axisTransform swap neg (x,0)) := by
  obtain ⟨η,hη,H⟩:=axis_neighborhood_constancy U F HO HF swap neg J HJ HU xref href x hx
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
theorem all_axes_open_fan_collapse {N:Nat} (U:K×K→Prop) (B C:K×K→Fin N→K)
    (HO:EuclideanOpen U) (HB:FlowInvariant U B) (HC:FlowInvariant U C)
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
  have HF:FlowInvariant U F:=by
    intro γ T hT hU hd
    exact Prod.ext (HB γ T hT hU hd) (HC γ T hT hU hd)
  let P:K×K→Prop:=fun p=>U p∧F p=F (axisTransform swap neg (xref,0))
  refine ⟨BoxInterior P,(euclideanOpen_iff_boxOpen _).2 (box_interior_open P),?_,?_⟩
  · intro x hx
    exact transformed_interval_interior U F ((euclideanOpen_iff_boxOpen U).1 HO) HF swap neg J HJ HU xref href x hx
  · intro p hp
    have h:=box_interior_subset P p hp
    have hU:U p:=h.1
    have hB:B p=B (axisTransform swap neg (xref,0)):=congrArg Prod.fst h.2
    have hC:C p=C (axisTransform swap neg (xref,0)):=congrArg Prod.snd h.2
    exact ⟨hU,hB,hC,fun i=>by rw [hB,hC]⟩

end
end R179Aronsson
