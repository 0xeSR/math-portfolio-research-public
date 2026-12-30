import AronssonBoundaryCollapse
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]

theorem boundary_reflect (U:K×K→Prop) (p:K×K)
    (H:BoxBoundary (fun q=>U (reflectX q)) p) : BoxBoundary U (reflectX p) := by
  refine ⟨?_,H.2⟩
  intro ε he
  obtain ⟨q,hq,hB⟩:=H.1 ε he
  exact ⟨reflectX q,hq,(reflect_box p q ε).2 hB⟩

theorem boundary_swap (U:K×K→Prop) (p:K×K)
    (H:BoxBoundary (fun q=>U (swapXY q)) p) : BoxBoundary U (swapXY p) := by
  refine ⟨?_,H.2⟩
  intro ε he
  obtain ⟨q,hq,hB⟩:=H.1 ε he
  exact ⟨swapXY q,hq,(swap_box p q ε).2 hB⟩

theorem bounded_reflect (U:K×K→Prop) (H:BoxBounded U) :
    BoxBounded (fun q=>U (reflectX q)) := by
  obtain ⟨M,hM,HM⟩:=H
  refine ⟨M,hM,?_⟩
  intro p hp
  have h:=HM (reflectX p) hp
  change ab (-p.1)≤M∧ab p.2≤M at h
  rw [ab_neg] at h
  exact h

theorem bounded_swap (U:K×K→Prop) (H:BoxBounded U) :
    BoxBounded (fun q=>U (swapXY q)) := by
  obtain ⟨M,hM,HM⟩:=H
  exact ⟨M,hM,fun p hp=>⟨(HM (swapXY p) hp).2,(HM (swapXY p) hp).1⟩⟩

theorem normalizedAt_reflect (γ:K→K×K) (t:K) (H:NormalizedAt γ t) :
    NormalizedAt (fun s=>reflectX (γ s)) t := by
  obtain ⟨h0,h1,h2⟩:=H
  change 0<gradNorm (reflectX (γ t)) ∧
    HasD (fun s=> -(γ s).1) t (((4/3)*cbrtSigned (-(γ t).1))/gradNorm (reflectX (γ t))) ∧
    HasD (fun s=>(γ s).2) t ((-(4/3)*cbrtSigned (γ t).2)/gradNorm (reflectX (γ t)))
  rw [gradNorm_reflect,cbrtSigned_neg]
  refine ⟨h0,?_,h2⟩
  have he:((4/3)*(-cbrtSigned (γ t).1))/gradNorm (γ t)= -(((4/3)*cbrtSigned (γ t).1)/gradNorm (γ t)):=by grind
  rw [he]
  exact d_negate _ _ _ h1

theorem d_time_neg (f:K→K) (t d:K) (H:HasD f (-t) d) :
    HasD (fun s=>f (-s)) t (-d) := by
  have h:=d_reverse f 0 t d (by rw [show (0:K)-t= -t by grind];exact H)
  have he:(fun s:K=>f (0-s))=(fun s=>f (-s)):=by funext s;congr 1;grind
  rw [he] at h
  exact h

theorem normalizedAt_swap_reverse (γ:K→K×K) (t:K) (H:NormalizedAt γ (-t)) :
    NormalizedAt (fun s=>swapXY (γ (-s))) t := by
  obtain ⟨h0,h1,h2⟩:=H
  change 0<gradNorm (swapXY (γ (-t))) ∧
    HasD (fun s=>(γ (-s)).2) t (((4/3)*cbrtSigned (γ (-t)).2)/gradNorm (swapXY (γ (-t)))) ∧
    HasD (fun s=>(γ (-s)).1) t ((-(4/3)*cbrtSigned (γ (-t)).1)/gradNorm (swapXY (γ (-t))))
  rw [gradNorm_swap]
  refine ⟨h0,?_,?_⟩
  · have h:=d_time_neg _ t _ h2
    have he: -((-(4/3)*cbrtSigned (γ (-t)).2)/gradNorm (γ (-t)))=
      ((4/3)*cbrtSigned (γ (-t)).2)/gradNorm (γ (-t)):=by grind
    rw [he] at h
    exact h
  · have h:=d_time_neg _ t _ h1
    have he: -(((4/3)*cbrtSigned (γ (-t)).1)/gradNorm (γ (-t)))=
      (-(4/3)*cbrtSigned (γ (-t)).1)/gradNorm (γ (-t)):=by grind
    rw [he] at h
    exact h

theorem boundaryInvariant_reflect {L:Type} (U:K×K→Prop) (F:K×K→L) (H:BoundaryInvariant U F) :
    BoundaryInvariant (fun p=>U (reflectX p)) (fun p=>F (reflectX p)) := by
  intro γ a c b hac hcb hBa hBb hU hd hL hR s t has hsb hat htb
  apply H (fun v=>reflectX (γ v)) a c b hac hcb
    (boundary_reflect U _ hBa) (boundary_reflect U _ hBb)
    hU (fun v hv hv'=>normalizedAt_reflect γ v (hd v hv hv')) ?_ ?_ s t has hsb hat htb
  · intro x y hax hxy hyc
    change gradNorm (reflectX (γ y))≤gradNorm (reflectX (γ x))
    rw [gradNorm_reflect,gradNorm_reflect]
    exact hL x y hax hxy hyc
  · intro x y hcx hxy hyb
    change gradNorm (reflectX (γ x))≤gradNorm (reflectX (γ y))
    rw [gradNorm_reflect,gradNorm_reflect]
    exact hR x y hcx hxy hyb

theorem boundaryInvariant_swap {L:Type} (U:K×K→Prop) (F:K×K→L) (H:BoundaryInvariant U F) :
    BoundaryInvariant (fun p=>U (swapXY p)) (fun p=>F (swapXY p)) := by
  intro γ a c b hac hcb hBa hBb hU hd hL hR s t has hsb hat htb
  let δ:=fun v:K=>swapXY (γ (-v))
  have h1:BoxBoundary U (δ (-b)):=by
    change BoxBoundary U (swapXY (γ (- -b)))
    rw [show - -b=b by grind]
    exact boundary_swap U _ hBb
  have h2:BoxBoundary U (δ (-a)):=by
    change BoxBoundary U (swapXY (γ (- -a)))
    rw [show - -a=a by grind]
    exact boundary_swap U _ hBa
  have h:=H δ (-b) (-c) (-a) (by grind) (by grind) h1 h2
    (fun v hv hv'=>hU (-v) (by grind) (by grind))
    (fun v hv hv'=>normalizedAt_swap_reverse γ v (hd (-v) (by grind) (by grind)))
    (fun x y hx hxy hy=>by
      change gradNorm (swapXY (γ (-y)))≤gradNorm (swapXY (γ (-x)))
      rw [gradNorm_swap,gradNorm_swap]
      exact hR (-y) (-x) (by grind) (by grind) (by grind))
    (fun x y hx hxy hy=>by
      change gradNorm (swapXY (γ (-x)))≤gradNorm (swapXY (γ (-y)))
      rw [gradNorm_swap,gradNorm_swap]
      exact hL (-y) (-x) (by grind) (by grind) (by grind))
    (-s) (-t) (by grind) (by grind) (by grind) (by grind)
  change F (swapXY (γ (- -s)))=F (swapXY (γ (- -t))) at h
  rw [show - -s=s by grind,show - -t=t by grind] at h
  exact h

theorem bounded_transform (U:K×K→Prop) (H:BoxBounded U) (swap neg:Bool) :
    BoxBounded (fun p=>U (axisTransform swap neg p)) := by
  cases swap <;> cases neg
  · exact H
  · exact bounded_reflect U H
  · exact bounded_swap U H
  · exact bounded_reflect (fun p=>U (swapXY p)) (bounded_swap U H)

theorem boundaryInvariant_transform {L:Type} (U:K×K→Prop) (F:K×K→L)
    (H:BoundaryInvariant U F) (swap neg:Bool) :
    BoundaryInvariant (fun p=>U (axisTransform swap neg p)) (fun p=>F (axisTransform swap neg p)) := by
  cases swap <;> cases neg
  · exact H
  · exact boundaryInvariant_reflect U F H
  · exact boundaryInvariant_swap U F H
  · exact boundaryInvariant_reflect (fun p=>U (swapXY p)) (fun p=>F (swapXY p)) (boundaryInvariant_swap U F H)

theorem boundary_axis_neighborhood_constancy {L:Type} (U:K×K→Prop) (F:K×K→L)
    (HO:BoxOpen U) (HB:BoxBounded U) (HF:BoundaryInvariant U F) (swap neg:Bool)
    (J:K→Prop) (HJ:PositiveOpenInterval J)
    (HU:∀x:K,J x→U (axisTransform swap neg (x,0))) (xref:K) (href:J xref) :
    ∀x:K,J x→∃η:K,0<η∧∀p:K×K,ab (p.1-x)<η→ab p.2<η→
      U (axisTransform swap neg p) ∧
      F (axisTransform swap neg p)=F (axisTransform swap neg (xref,0)) :=
  boundary_positive_axis_neighborhood (fun p=>U (axisTransform swap neg p))
    (fun p=>F (axisTransform swap neg p)) (boxOpen_transform U HO swap neg)
    (bounded_transform U HB swap neg)
    (boundaryInvariant_transform U F HF swap neg) J HJ HU xref href

theorem boundary_transformed_interval_interior {L:Type} (U:K×K→Prop) (F:K×K→L)
    (HO:BoxOpen U) (HD:BoxBounded U) (HF:BoundaryInvariant U F) (swap neg:Bool)
    (J:K→Prop) (HJ:PositiveOpenInterval J)
    (HU:∀x:K,J x→U (axisTransform swap neg (x,0))) (xref:K) (href:J xref)
    (x:K) (hx:J x) :
    BoxInterior (fun p=>U p∧F p=F (axisTransform swap neg (xref,0)))
      (axisTransform swap neg (x,0)) := by
  obtain ⟨η,hη,H⟩:=boundary_axis_neighborhood_constancy U F HO HD HF swap neg J HJ HU xref href x hx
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
theorem all_axes_open_fan_collapse_boundary {N:Nat} (U:K×K→Prop) (B C:K×K→Fin N→K)
    (HO:EuclideanOpen U) (HD:BoxBounded U) (HB:BoundaryInvariant U B) (HC:BoundaryInvariant U C)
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
  have HF:BoundaryInvariant U F:=by
    intro γ a c b hac hcb hBa hBb hU hd hL hR s t has hsb hat htb
    exact Prod.ext (HB γ a c b hac hcb hBa hBb hU hd hL hR s t has hsb hat htb) (HC γ a c b hac hcb hBa hBb hU hd hL hR s t has hsb hat htb)
  let P:K×K→Prop:=fun p=>U p∧F p=F (axisTransform swap neg (xref,0))
  refine ⟨BoxInterior P,(euclideanOpen_iff_boxOpen _).2 (box_interior_open P),?_,?_⟩
  · intro x hx
    exact boundary_transformed_interval_interior U F ((euclideanOpen_iff_boxOpen U).1 HO) HD HF swap neg J HJ HU xref href x hx
  · intro p hp
    have h:=box_interior_subset P p hp
    have hU:U p:=h.1
    have hB:B p=B (axisTransform swap neg (xref,0)):=congrArg Prod.fst h.2
    have hC:C p=C (axisTransform swap neg (xref,0)):=congrArg Prod.snd h.2
    exact ⟨hU,hB,hC,fun i=>by rw [hB,hC]⟩

end
end R179Aronsson
