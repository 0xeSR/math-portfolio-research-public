import PauliAxes
namespace TwoLocalStabilizer
open Finset

def singleLabel {V : Type*} [DecidableEq V] (u : V) (a : Axis) (x : V) : Option Axis := if x=u then some a else none

theorem single_pair_form {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (_huv : u≠v) (a b c : Axis) :
    commForm (singleLabel u a) (pairLabel u v b c)=anti (some a) (some b) := by
  unfold commForm
  have h := sum_subset (s₁:={u}) (s₂:=univ) (f:=fun x=>anti (singleLabel u a x) (pairLabel u v b c x)) (subset_univ _) (by intro x _ hx;have h1 : x≠u := fun he=>hx (by simp [he]);simp [singleLabel,anti,h1])
  rw [←h,sum_singleton]
  simp [singleLabel,pairLabel]

theorem singleton_axis_agreement {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (huv : u≠v) (a b c : Axis)
    (hcomm : commForm (singleLabel u a) (pairLabel u v b c)=0) : a=b := by
  rw [single_pair_form u v huv] at hcomm
  by_contra h;simp [anti,h] at hcomm

theorem all_incident_axes_equal {V : Type*} [Fintype V] [DecidableEq V] (E : V→V→Axis→Axis→Prop)
    (hne : ∀u v a b,E u v a b→u≠v)
    (hcomm : ∀u v w a b c d,E u v a b→E u w c d→commForm (pairLabel u v a b) (pairLabel u w c d)=0)
    (hnoBell : ∀u v a b c d,E u v a b→E u v c d→a=c ∧ b=d) :
    ∃axis : V→Axis,∀u v a b,E u v a b→axis u=a := by
  classical
  have he : ∀u v w a b c d,E u v a b→E u w c d→a=c := by
    intro u v w a b c d h1 h2
    by_cases h:v=w
    · subst w;exact (hnoBell u v a b c d h1 h2).1
    · exact distinct_pair_axis_agreement u v w (hne u v a b h1) (hne u w c d h2) h a b c d (hcomm u v w a b c d h1 h2)
  let axis : V→Axis := fun u=>if h : ∃a:Axis,∃v b,E u v a b then Classical.choose h else 0
  refine ⟨axis,?_⟩
  intro u v a b h
  have hx : ∃a:Axis,∃v b,E u v a b := ⟨a,v,b,h⟩
  dsimp [axis]
  rw [dif_pos hx]
  obtain ⟨w,d,hd⟩ := Classical.choose_spec hx
  exact he u w v _ _ _ _ hd h

theorem global_axes_with_singletons {V : Type*} [Fintype V] [DecidableEq V] (E : V→V→Axis→Axis→Prop) (S : V→Axis→Prop)
    (hne : ∀u v a b,E u v a b→u≠v)
    (hsym : ∀u v a b,E u v a b→E v u b a)
    (hcomm : ∀u v w a b c d,E u v a b→E u w c d→commForm (pairLabel u v a b) (pairLabel u w c d)=0)
    (hnoBell : ∀u v a b c d,E u v a b→E u v c d→a=c ∧ b=d)
    (hsingle : ∀u a b,S u a→S u b→a=b)
    (hscomm : ∀u v a b c,S u a→E u v b c→commForm (singleLabel u a) (pairLabel u v b c)=0) :
    ∃axis : V→Axis,(∀u v a b,E u v a b→axis u=a ∧ axis v=b) ∧ (∀u a,S u a→axis u=a) := by
  classical
  obtain ⟨edgeAxis,haxis⟩ := all_incident_axes_equal E hne hcomm hnoBell
  let axis : V→Axis := fun u=>if h : ∃a,S u a then Classical.choose h else edgeAxis u
  have hE : ∀u v a b,E u v a b→axis u=a := by
    intro u v a b h
    by_cases hs : ∃c,S u c
    · dsimp [axis];rw [dif_pos hs]
      exact singleton_axis_agreement u v (hne u v a b h) _ a b (hscomm u v _ a b (Classical.choose_spec hs) h)
    · dsimp [axis];rw [dif_neg hs];exact haxis u v a b h
  refine ⟨axis,fun u v a b h=>⟨hE u v a b h,hE v u b a (hsym u v a b h)⟩,?_⟩
  intro u a h
  have hs : ∃c,S u c := ⟨a,h⟩
  dsimp [axis];rw [dif_pos hs]
  exact hsingle u _ a (Classical.choose_spec hs) h

#print axioms global_axes_with_singletons
#print axioms single_pair_form
#print axioms singleton_axis_agreement
#print axioms all_incident_axes_equal
end TwoLocalStabilizer
