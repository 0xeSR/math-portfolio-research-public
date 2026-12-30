import AronssonNeighborhood
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]

def reflectX (p:K×K) : K×K := (-p.1,p.2)
def swapXY (p:K×K) : K×K := (p.2,p.1)

theorem boxOpen_reflect (U:K×K→Prop) (H:BoxOpen U) :
    BoxOpen (fun p=>U (reflectX p)) := by
  intro p hp
  obtain ⟨δ,hδ,h⟩:=H (reflectX p) hp
  refine ⟨δ,hδ,?_⟩
  intro q h1 h2
  apply h
  · change ab (-q.1-(-p.1))<δ
    rw [show -q.1-(-p.1)= -(q.1-p.1) by grind,ab_neg]
    exact h1
  · exact h2

theorem boxOpen_swap (U:K×K→Prop) (H:BoxOpen U) :
    BoxOpen (fun p=>U (swapXY p)) := by
  intro p hp
  obtain ⟨δ,hδ,h⟩:=H (swapXY p) hp
  exact ⟨δ,hδ,fun q h1 h2=>h (swapXY q) h2 h1⟩

theorem d_negate (f:K→K) (t d:K) (H:HasD f t d) :
    HasD (fun s=>-f s) t (-d) := by
  have h:=d_comp (fun x:K=>(-1)*x+0) f t (-1) d (d_linear (-1) 0 (f t)) H
  have hF:(fun s:K=>(-1)*f s+0)=(fun s=>-f s):=by funext s;grind
  rw [hF,show (-1)*d= -d by grind] at h
  exact h

theorem d_reverse (f:K→K) (T t d:K) (H:HasD f (T-t) d) :
    HasD (fun s=>f (T-s)) t (-d) := by
  have he:(-1)*t+T=T-t:=by grind
  rw [←he] at H
  have h:=d_comp f (fun s:K=>(-1)*s+T) t d (-1) H (d_linear (-1) T t)
  have hF:(fun s:K=>f ((-1)*s+T))=(fun s=>f (T-s)):=by
    funext s
    congr 1
    grind
  rw [hF,show d*(-1)= -d by grind] at h
  exact h

theorem flowInvariant_reflect {L:Type} (U:K×K→Prop) (F:K×K→L) (H:FlowInvariant U F) :
    FlowInvariant (fun p=>U (reflectX p)) (fun p=>F (reflectX p)) := by
  intro γ T hT hU hd
  apply H (fun t=>reflectX (γ t)) T hT hU
  intro t ht htT
  obtain ⟨h1,h2⟩:=hd t ht htT
  constructor
  · change HasD (fun s=> -(γ s).1) t ((4/3)*cbrtSigned (-(γ t).1))
    rw [cbrtSigned_neg,show (4/3)*(-cbrtSigned (γ t).1)= -((4/3)*cbrtSigned (γ t).1) by grind]
    exact d_negate _ _ _ h1
  · exact h2

theorem flowInvariant_swap {L:Type} (U:K×K→Prop) (F:K×K→L) (H:FlowInvariant U F) :
    FlowInvariant (fun p=>U (swapXY p)) (fun p=>F (swapXY p)) := by
  intro γ T hT hU hd
  have h:=H (fun t=>swapXY (γ (T-t))) T hT
    (fun t ht htT=>hU (T-t) (by grind) (by grind))
    (fun t ht htT=>by
      obtain ⟨h1,h2⟩:=hd (T-t) (by grind) (by grind)
      constructor
      · change HasD (fun s=>(γ (T-s)).2) t ((4/3)*cbrtSigned (γ (T-t)).2)
        have h:=d_reverse _ T t _ h2
        rw [show -(-(4/3)*cbrtSigned (γ (T-t)).2)=(4/3)*cbrtSigned (γ (T-t)).2 by grind] at h
        exact h
      · change HasD (fun s=>(γ (T-s)).1) t (-(4/3)*cbrtSigned (γ (T-t)).1)
        have h:=d_reverse _ T t _ h1
        rw [show -((4/3)*cbrtSigned (γ (T-t)).1)= -(4/3)*cbrtSigned (γ (T-t)).1 by grind] at h
        exact h)
  change F (swapXY (γ (T-0)))=F (swapXY (γ (T-T))) at h
  rw [show T-0=T by grind,show T-T=0 by grind] at h
  exact h.symm

def axisTransform (swap neg:Bool) (p:K×K) : K×K :=
  let q:=if neg then reflectX p else p
  if swap then swapXY q else q

theorem boxOpen_transform (U:K×K→Prop) (H:BoxOpen U) (swap neg:Bool) :
    BoxOpen (fun p=>U (axisTransform swap neg p)) := by
  cases swap <;> cases neg
  · exact H
  · exact boxOpen_reflect U H
  · exact boxOpen_swap U H
  · exact boxOpen_reflect (fun p=>U (swapXY p)) (boxOpen_swap U H)

theorem flowInvariant_transform {L:Type} (U:K×K→Prop) (F:K×K→L)
    (H:FlowInvariant U F) (swap neg:Bool) :
    FlowInvariant (fun p=>U (axisTransform swap neg p)) (fun p=>F (axisTransform swap neg p)) := by
  cases swap <;> cases neg
  · exact H
  · exact flowInvariant_reflect U F H
  · exact flowInvariant_swap U F H
  · exact flowInvariant_reflect (fun p=>U (swapXY p)) (fun p=>F (swapXY p)) (flowInvariant_swap U F H)

theorem axis_neighborhood_constancy {L:Type} (U:K×K→Prop) (F:K×K→L)
    (HO:BoxOpen U) (HF:FlowInvariant U F) (swap neg:Bool)
    (J:K→Prop) (HJ:PositiveOpenInterval J)
    (HU:∀x:K,J x→U (axisTransform swap neg (x,0))) (xref:K) (href:J xref) :
    ∀x:K,J x→∃η:K,0<η∧∀p:K×K,ab (p.1-x)<η→ab p.2<η→
      U (axisTransform swap neg p) ∧
      F (axisTransform swap neg p)=F (axisTransform swap neg (xref,0)) :=
  positive_axis_neighborhood (fun p=>U (axisTransform swap neg p))
    (fun p=>F (axisTransform swap neg p)) (boxOpen_transform U HO swap neg)
    (flowInvariant_transform U F HF swap neg) J HJ HU xref href

/-- R179 near-axis proposition, for all four axis rays. The booleans
    select axis and sign, and the neighborhood uses their actual isometry.
    The affine line has the fixed labels at the reference point of I. -/
theorem all_axes_fan_line {N:Nat} (U:K×K→Prop) (B C:K×K→Fin N→K)
    (HO:BoxOpen U) (HB:FlowInvariant U B) (HC:FlowInvariant U C) (swap neg:Bool)
    (J:K→Prop) (HJ:PositiveOpenInterval J)
    (HU:∀x:K,J x→U (axisTransform swap neg (x,0))) (xref:K) (href:J xref) :
    ∀x:K,J x→∃η:K,0<η∧∀p:K×K,ab (p.1-x)<η→ab p.2<η→
      U (axisTransform swap neg p) ∧
      ∀i:Fin N,
        aronsson (axisTransform swap neg p)*B (axisTransform swap neg p) i+
          C (axisTransform swap neg p) i=
        aronsson (axisTransform swap neg p)*B (axisTransform swap neg (xref,0)) i+
          C (axisTransform swap neg (xref,0)) i := by
  intro x hx
  obtain ⟨ηB,hB,PB⟩:=axis_neighborhood_constancy U B HO HB swap neg J HJ HU xref href x hx
  obtain ⟨ηC,hC,PC⟩:=axis_neighborhood_constancy U C HO HC swap neg J HJ HU xref href x hx
  obtain ⟨η,hη,hηB,hηC⟩:=minpos ηB ηC hB hC
  refine ⟨η,hη,?_⟩
  intro p hx1 hy1
  have h1:=PB p (by grind) (by grind)
  have h2:=PC p (by grind) (by grind)
  exact ⟨h1.1,fun i=>by rw [h1.2,h2.2]⟩

end
end R179Aronsson
