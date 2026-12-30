import SmartPlanarLegendre
open Lean.Grind SmartRealCompactness
set_option linter.unusedSectionVars false
namespace SmartPlanarCrossing
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]

noncomputable def minK (a b:K):K:=by classical exact if a≤b then a else b

def Near (a b δ:K):Prop := -δ<a-b ∧ a-b<δ

def ScalarCont (f:K→K):Prop :=
  ∀x ε,0<ε→∃δ,0<δ∧∀t,Near t x δ→Near (f t) (f x) ε

def DownCross (f:K→K):Prop :=
  ∀x,f x=0→∃δ,0<δ∧(∀t,x-δ<t→t<x→0<f t)∧(∀t,x<t→t<x+δ→f t<0)

theorem sup_positive_zero (sup:SupExists (K:=K))(f:K→K)(hc:ScalarCont f)
    (a b:K)(hab:a<b)(ha:0<f a)(hb:f b<0):
    ∃c,a≤c∧c≤b∧f c=0∧
      ∀ε,0<ε→∃t,a≤t∧t≤b∧0<f t∧c-ε≤t∧t≤c := by
  let S:K→Prop:=fun t=>a≤t∧t≤b∧0<f t
  obtain ⟨c,hUpper,hNear⟩:=sup S ⟨a,by unfold S;grind⟩ ⟨b,fun t ht=>ht.2.1⟩
  have hac:a≤c:=hUpper a (by unfold S;grind)
  have hcb:c≤b:=by
    by_cases h:c≤b
    · exact h
    · obtain ⟨t,ht,htn⟩:=hNear ((c-b)/2) (by grind)
      have :=ht.2.1
      grind
  have hz:f c=0:=by
    by_cases hp:0<f c
    · have hlt:c<b:=by
        by_cases he:c=b
        · rw [he] at hp;grind
        · grind
      obtain ⟨δ,hd,hcont⟩:=hc c (f c/2) (by grind)
      let t:=c+minK δ (b-c)/2
      have hdt:0<minK δ (b-c):=by
        unfold minK
        split <;> grind
      have hmn1:minK δ (b-c)≤δ:=by
        unfold minK
        split <;> grind
      have hmn2:minK δ (b-c)≤b-c:=by
        unfold minK
        split <;> grind
      have ht:Near t c δ:=by unfold Near t;grind
      have hft:=hcont t ht
      have hS:S t:=by unfold S Near t at *;grind
      have hno:=hUpper t hS
      unfold t at hno
      grind
    · by_cases hn:f c<0
      · obtain ⟨δ,hd,hcont⟩:=hc c (-f c/2) (by grind)
        obtain ⟨t,ht,htn⟩:=hNear (δ/2) (by grind)
        have hut:=hUpper t ht
        have hnear:Near t c δ:=by unfold Near;grind
        have hft:=hcont t hnear
        have hpos:=ht.2.2
        unfold Near at hft
        grind
      · grind
  refine ⟨c,hac,hcb,hz,?_⟩
  intro ε he
  obtain ⟨t,ht,htn⟩:=hNear ε he
  exact ⟨t,ht.1,ht.2.1,ht.2.2,htn,hUpper t ht⟩

theorem no_upcross (sup:SupExists (K:=K))(f:K→K)(hc:ScalarCont f)(hd:DownCross f)
    (a b:K)(hab:a<b)(ha:f a<0)(hb:0<f b):False := by
  let g:K→K:=fun t=> -f t
  have hg:ScalarCont g:=by
    intro x ε he
    obtain ⟨δ,hδ,h⟩:=hc x ε he
    refine ⟨δ,hδ,?_⟩
    intro t ht
    have hh:=h t ht
    unfold Near g at *;grind
  obtain ⟨c,hac,hcb,hz,happrox⟩:=sup_positive_zero sup g hg a b hab (by unfold g;grind) (by unfold g;grind)
  have hfc:f c=0:=by unfold g at hz;grind
  obtain ⟨δ,hδ,hleft,_⟩:=hd c hfc
  obtain ⟨t,_,_,htpos,htnear,htle⟩:=happrox (δ/2) (by grind)
  have htlt:t<c:=by unfold g at htpos;grind
  have hft:=hleft t (by grind) htlt
  unfold g at htpos
  grind

theorem unique_downcross (sup:SupExists (K:=K))(f:K→K)(hc:ScalarCont f)(hd:DownCross f)
    (a b:K)(ha:f a=0)(hb:f b=0):a=b := by
  by_cases h:a=b
  · exact h
  · have hne:∀c d,c<d→f c=0→f d=0→False:=by
      intro c d hcd hc0 hd0
      obtain ⟨δ,hδ,_,hr⟩:=hd c hc0
      obtain ⟨η,hη,hl,_⟩:=hd d hd0
      let u:=c+minK δ (d-c)/3
      let v:=d-minK η (d-c)/3
      have h1:0<minK δ (d-c)∧minK δ (d-c)≤δ∧minK δ (d-c)≤d-c:=by
        unfold minK;split <;> grind
      have h2:0<minK η (d-c)∧minK η (d-c)≤η∧minK η (d-c)≤d-c:=by
        unfold minK;split <;> grind
      have hu:c<u∧u<c+δ:=by unfold u;grind
      have hv:d-η<v∧v<d:=by unfold v;grind
      have huv:u<v:=by unfold u v;grind
      exact no_upcross sup f hc hd u v huv (hr u hu.1 hu.2) (hl v hv.1 hv.2)
    by_cases hl:a<b
    · exact False.elim (hne a b hl ha hb)
    · exact False.elim (hne b a (by grind) hb ha)

#print axioms sup_positive_zero
#print axioms unique_downcross
end SmartPlanarCrossing
