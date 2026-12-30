import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
namespace TwoLocalStabilizer
open Finset
abbrev Axis := Fin 3

def anti (a b : Option Axis) : ZMod 2 := match a,b with
| some a,some b=>if a=b then 0 else 1
| _,_=>0

def pairLabel {V : Type*} [DecidableEq V] (u v : V) (a b : Axis) (x : V) : Option Axis :=
  if x=u then some a else if x=v then some b else none

def commForm {V : Type*} [Fintype V] (p q : V→Option Axis) : ZMod 2 := ∑x,anti (p x) (q x)

theorem same_pair_form {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (huv : u≠v) (a b c d : Axis) :
    commForm (pairLabel u v a b) (pairLabel u v c d)=anti (some a) (some c)+anti (some b) (some d) := by
  unfold commForm
  have h := sum_subset (s₁:={u,v}) (s₂:=univ) (f:=fun x=>anti (pairLabel u v a b x) (pairLabel u v c d x)) (subset_univ _) (by intro x _ hx;have h1 : x≠u := fun he=>hx (by simp [he]);have h2 : x≠v := fun he=>hx (by simp [he]);simp [pairLabel,anti,h1,h2])
  rw [←h,sum_pair huv]
  simp [pairLabel,Ne.symm huv]

theorem distinct_pair_form {V : Type*} [Fintype V] [DecidableEq V] (u v w : V) (huv : u≠v) (_huw : u≠w) (hvw : v≠w) (a b c d : Axis) :
    commForm (pairLabel u v a b) (pairLabel u w c d)=anti (some a) (some c) := by
  unfold commForm
  have h := sum_subset (s₁:={u,v}) (s₂:=univ) (f:=fun x=>anti (pairLabel u v a b x) (pairLabel u w c d x)) (subset_univ _) (by intro x _ hx;have h1 : x≠u := fun he=>hx (by simp [he]);have h2 : x≠v := fun he=>hx (by simp [he]);simp [pairLabel,anti,h1,h2])
  rw [←h,sum_pair huv]
  simp [pairLabel,anti,Ne.symm huv,hvw]

theorem same_pair_two_axes {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (huv : u≠v) (a b c d : Axis)
    (hcomm : commForm (pairLabel u v a b) (pairLabel u v c d)=0) (hdiff : a≠c ∨ b≠d) : a≠c ∧ b≠d := by
  rw [same_pair_form u v huv] at hcomm
  by_cases h1:a=c <;> by_cases h2:b=d <;> simp [anti,h1,h2] at *

theorem distinct_pair_axis_agreement {V : Type*} [Fintype V] [DecidableEq V] (u v w : V) (huv : u≠v) (huw : u≠w) (hvw : v≠w) (a b c d : Axis)
    (hcomm : commForm (pairLabel u v a b) (pairLabel u w c d)=0) : a=c := by
  rw [distinct_pair_form u v w huv huw hvw] at hcomm
  by_contra h
  simp [anti,h] at hcomm

theorem bell_pair_isolation {V : Type*} [Fintype V] [DecidableEq V] (u v w : V) (huv : u≠v) (huw : u≠w) (hvw : v≠w) (a b c d e f : Axis)
    (hbell : a≠c) (h1 : commForm (pairLabel u v a b) (pairLabel u w e f)=0)
    (h2 : commForm (pairLabel u v c d) (pairLabel u w e f)=0) : False :=
  hbell ((distinct_pair_axis_agreement u v w huv huw hvw a b e f h1).trans (distinct_pair_axis_agreement u v w huv huw hvw c d e f h2).symm)

#print axioms same_pair_form
#print axioms distinct_pair_form
#print axioms same_pair_two_axes
#print axioms distinct_pair_axis_agreement
#print axioms bell_pair_isolation
end TwoLocalStabilizer
