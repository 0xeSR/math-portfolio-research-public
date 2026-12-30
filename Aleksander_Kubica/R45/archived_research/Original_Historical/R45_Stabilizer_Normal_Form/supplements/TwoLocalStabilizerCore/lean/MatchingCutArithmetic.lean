import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace TwoLocalStabilizer
open Finset

theorem common_axis_cut_value {I : Type*} (edges : Finset I) (w : I→ℝ) (cut : I→Bool) :
    ∑i∈edges,w i*(1-(if cut i then -1 else 1))/4=(∑i∈edges.filter (fun i=>cut i=true),w i)/2 := by
  classical
  rw [sum_filter]
  simp_rw [div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  cases cut i <;> simp
  ring

theorem pendant_replacement_gain (mo ml : ℝ) (ho : 0≤mo) (_hl : 0≤ml) (hpos : 0<mo+ml) :
    (2*mo+ml)-3*(mo+ml)/4=5*mo/4+ml/4 ∧ 0<5*mo/4+ml/4 := by
  exact ⟨by ring,by linarith⟩

theorem cut_gap_transfer (n opt cut : ℝ) (hcut : cut≤opt) :
    ((2*n+opt/2)-(2*n+cut/2))*2=opt-cut ∧ 0≤(2*n+opt/2)-(2*n+cut/2) := by
  exact ⟨by ring,by linarith⟩

#print axioms common_axis_cut_value
#print axioms pendant_replacement_gain
#print axioms cut_gap_transfer
end TwoLocalStabilizer
