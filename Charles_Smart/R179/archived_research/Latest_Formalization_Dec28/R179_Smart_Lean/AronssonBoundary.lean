import AronssonGlobalNorm
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R179Aronsson
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]

def CurveContinuous (γ:K→K×K) : Prop :=
  ∀t ε:K,0<ε→∃δ:K,0<δ∧∀s:K,ab (s-t)<δ→InBox (γ t) (γ s) ε

def BoxClosure (U:K×K→Prop) (p:K×K) : Prop :=
  ∀ε:K,0<ε→∃q:K×K,U q∧InBox p q ε

def BoxBoundary (U:K×K→Prop) (p:K×K) : Prop := BoxClosure U p∧¬U p

def BoxBounded (U:K×K→Prop) : Prop :=
  ∃M:K,0<M∧∀p:K×K,U p→ab p.1≤M∧ab p.2≤M

theorem hasD_continuous (f:K→K) (x d:K) (H:HasD f x d) : ScalarContinuous f x := by
  intro ε he
  let C:=ab d+1
  have hC:0<C:=by unfold C;have h:=ab_nonneg d;grind
  obtain ⟨δ,hδ,HD⟩:=scalar_error_including_zero f x d 1 (by grind) H
  obtain ⟨η,hη,hηδ,hηε⟩:=minpos δ (ε/C) hδ (positive_div _ _ he hC)
  refine ⟨η,hη,?_⟩
  intro y hy
  have h:=HD (y-x) (by grind)
  have hd:=ab_diff_from_error f x d (y-x) 1 (by grind) h
  have hEq:x+(y-x)=y:=by grind
  rw [hEq] at hd
  have hm:=OrderedRing.mul_lt_mul_of_pos_left (by grind:ab (y-x)<ε/C) hC
  rw [cancel_fraction ε C hC] at hm
  change ab (f y-f x)≤C*ab (y-x) at hd
  grind

theorem normalized_curve_continuous (γ:K→K×K) (H:∀t:K,NormalizedAt γ t) :
    CurveContinuous γ := by
  intro t ε hε
  obtain ⟨δ1,hδ1,H1⟩:=hasD_continuous _ _ _ (H t).2.1 ε hε
  obtain ⟨δ2,hδ2,H2⟩:=hasD_continuous _ _ _ (H t).2.2 ε hε
  obtain ⟨δ,hδ,h1,h2⟩:=minpos δ1 δ2 hδ1 hδ2
  exact ⟨δ,hδ,fun s hs=>⟨H1 s (by grind),H2 s (by grind)⟩⟩

theorem curve_open_preimage (U:K×K→Prop) (HO:BoxOpen U) (γ:K→K×K)
    (HC:CurveContinuous γ) (t:K) (ht:U (γ t)) :
    ∃δ:K,0<δ∧∀s:K,ab (s-t)<δ→U (γ s) := by
  obtain ⟨ε,hε,H⟩:=HO (γ t) ht
  obtain ⟨δ,hδ,H'⟩:=HC t ε hε
  exact ⟨δ,hδ,fun s hs=>H (γ s) (H' s hs).1 (H' s hs).2⟩

theorem first_forward_boundary (U:K×K→Prop) (HO:BoxOpen U) (γ:K→K×K)
    (HC:CurveContinuous γ) (a b:K) (hab:a<b) (ha:U (γ a)) (hb:¬U (γ b)) :
    ∃z:K,a<z∧BoxBoundary U (γ z)∧∀t:K,a≤t→t<z→U (γ t) := by
  let P:K→Prop:=fun v=>a≤v∧v≤b∧∀t:K,a≤t→t<v→U (γ t)
  have hPa:P a:=by unfold P;grind
  obtain ⟨z,hup,hlow⟩:=CompleteOrder.supremum P ⟨a,hPa⟩ ⟨b,fun v hv=>hv.2.1⟩
  have hza:a≤z:=hup a hPa
  have hzb:z≤b:=hlow b (fun v hv=>hv.2.1)
  obtain ⟨δ,hδ,H⟩:=curve_open_preimage U HO γ HC a ha
  obtain ⟨d,hd,hdd,hdb⟩:=minpos δ (b-a) hδ (by grind)
  have hPd:P (a+d):=by
    refine ⟨by grind,by grind,?_⟩
    intro t ht ht'
    apply H
    exact ab_bounds_lt _ _ (by grind) (by grind)
  have hz:a<z:=by have h:=hup (a+d) hPd;grind
  have hAll:∀t:K,a≤t→t<z→U (γ t):=by
    intro t ht ht'
    by_cases he:∃v:K,P v∧t<v
    · obtain ⟨v,hv,htv⟩:=he
      exact hv.2.2 t ht htv
    · have hh:=hlow t (fun v hv=>by
        by_cases ht':v≤t
        · exact ht'
        · exact False.elim (he ⟨v,hv,by grind⟩))
      grind
  have hCL:BoxClosure U (γ z):=by
    intro ε hε
    obtain ⟨δ',hδ',H'⟩:=HC z ε hε
    obtain ⟨d',hd',hdδ',hdza⟩:=minpos δ' (z-a) hδ' (by grind)
    refine ⟨γ (z-d'),hAll _ (by grind) (by grind),H' _ ?_⟩
    exact ab_bounds_lt _ _ (by grind) (by grind)
  have hOut:¬U (γ z):=by
    intro hzU
    by_cases he:z=b
    · rw [he] at hzU
      exact hb hzU
    · obtain ⟨δ',hδ',H'⟩:=curve_open_preimage U HO γ HC z hzU
      obtain ⟨d',hd',hdd',hdb'⟩:=minpos δ' (b-z) hδ' (by grind)
      have hP:P (z+d'):=by
        refine ⟨by grind,by grind,?_⟩
        intro t hta htv
        by_cases ht:t<z
        · exact hAll t hta ht
        · apply H'
          exact ab_bounds_lt _ _ (by grind) (by grind)
      have h:=hup _ hP
      grind
  exact ⟨z,hz,⟨hCL,hOut⟩,hAll⟩

theorem first_backward_boundary (U:K×K→Prop) (HO:BoxOpen U) (γ:K→K×K)
    (HC:CurveContinuous γ) (a b:K) (hab:b<a) (ha:U (γ a)) (hb:¬U (γ b)) :
    ∃z:K,z<a∧BoxBoundary U (γ z)∧∀t:K,z<t→t≤a→U (γ t) := by
  let rγ:=fun t:K=>γ (-t)
  have hC:CurveContinuous rγ:=by
    intro t ε hε
    obtain ⟨δ,hδ,H⟩:=HC (-t) ε hε
    refine ⟨δ,hδ,?_⟩
    intro s hs
    apply H
    rw [show -s-(-t)= -(s-t) by grind,ab_neg]
    exact hs
  have hea:U (rγ (-a)):=by unfold rγ;rw [show - -a=a by grind];exact ha
  have heb:¬U (rγ (-b)):=by unfold rγ;rw [show - -b=b by grind];exact hb
  obtain ⟨z,hza,hB,hAll⟩:=first_forward_boundary U HO rγ hC (-a) (-b) (by grind) hea heb
  refine ⟨-z,by grind,hB,?_⟩
  intro t hz ht
  have h:=hAll (-t) (by grind) (by grind)
  unfold rγ at h
  rw [show - -t=t by grind] at h
  exact h

theorem globalCurve_outside_both (U:K×K→Prop) (HB:BoxBounded U)
    (R σ s t:K) (hR:0<R) (hσ:σ=1∨σ= -1) :
    (∃a:K,a<s∧¬U (globalCurve R σ a))∧(∃b:K,t<b∧¬U (globalCurve R σ b)) := by
  obtain ⟨M,hM,HM⟩:=HB
  have hC:0<cube R:=by have h:=cube_lt 0 R (by grind) hR;unfold cube at *;grind
  have hT:=fullTime_positive R hR
  let a:= -M-ab s-1
  let b:=M+ab t+fullTime R+1
  have hs:=ab_self_bounds s
  have ht:=ab_self_bounds t
  have has:a<s:=by unfold a;have h:=ab_nonneg s;grind
  have htb:t<b:=by unfold b;have h:=ab_nonneg t;grind
  refine ⟨⟨a,has,?_⟩,⟨b,htb,?_⟩⟩
  · intro h
    have hneg:a≤0:=by unfold a;have hh:=ab_nonneg s;grind
    rw [globalCurve_left R σ a hneg] at h
    have hBound:ab (σ*(cube R-a))≤M:=(HM _ h).2
    rw [ab_mul,ab_eq_nonneg (cube R-a) (by grind)] at hBound
    have hsig:ab σ=1:=by
      rcases hσ with hs|hs
      · rw [hs,ab_eq_nonneg 1 (by grind)]
      · rw [hs,ab_neg,ab_eq_nonneg 1 (by grind)]
    rw [hsig] at hBound
    have haM:a< -M:=by unfold a;have hh:=ab_nonneg s;grind
    grind
  · intro h
    have hbT:fullTime R≤b:=by unfold b;have hh:=ab_nonneg t;grind
    rw [globalCurve_right R σ b hR hbT] at h
    have hBound:ab (cube R+b-fullTime R)≤M:=(HM _ h).1
    rw [ab_eq_nonneg _ (by grind)] at hBound
    have hbM:M+fullTime R<b:=by unfold b;have hh:=ab_nonneg t;grind
    grind

end
end R179Aronsson
