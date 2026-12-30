import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SmartR195AdjacentCorner

/-- Cancellation at the balance point of the two-corner Green-tent objective. -/
theorem balanced_objective (z u K L e n : ℝ)
    (hn : (z+u+K)*n=z*L+K*e) :
    (z+u+K)*(L*z*(L-n)+K*e*(n-e)) =
      z*(u+K)*L^2-K*(z+u)*e^2 := by
  calc
    _ = (z+u+K)*(z*L^2-K*e^2)+(K*e-z*L)*((z+u+K)*n) := by ring
    _ = _ := by rw [hn]; ring

/-- The first branch strictly improves the wedge at the uncorrected width. -/
theorem endpoint_strict (z u J U W e A : ℝ)
    (hz : 0 < z) (hw : 0 < W) (hU : z=U*J)
    (hJ : J=z+u) (hJpos : 0 < J)
    (hreach : e<U*W) (hA : 2*A*J=z*u*W^2) :
    2*A < z*W*(W-e) := by
  by_contra! hcontra
  have hmul := mul_le_mul_of_nonneg_right hcontra hJpos.le
  have hr : 0 < z*W*(U*W-e)*J := mul_pos (mul_pos (mul_pos hz hw) (sub_pos.mpr hreach)) hJpos
  rw [hA] at hmul
  have hid : z*W*(W-e)*J - z*u*W^2 = z*W*(U*W-e)*J := by
    rw [show u=J-z by linarith] ; rw [hU]; ring
  linarith

/-- The balanced branch's gap is positive if the wedge reaches a genuine next corner. -/
theorem balance_strict (z u J U K W e A : ℝ)
    (hU : z=U*J) (hJ : J=z+u) (hJpos : 0 < J)
    (hK : 0 < K) (he : 0 ≤ e)
    (hreach : e<U*W) (hA : 2*A*J=z*u*W^2) :
    2*A*(J+K) < z*(u+K)*W^2-K*J*e^2 := by
  have hp : 0 < U*W-e := sub_pos.mpr hreach
  have hs : 0 < U*W+e := by linarith
  have hpos : 0 < K*J*((U*W)^2-e^2) := by
    apply mul_pos (mul_pos hK hJpos)
    nlinarith [mul_pos hp hs]
  have hid : J*(z*(u+K)*W^2-K*J*e^2)-2*A*J*(J+K) =
      K*J^2*((U*W)^2-e^2) := by
    rw [hA]
    rw [show u=J-z by linarith] ; rw [hU]; ring
  have hpos' : 0 < K*J^2*((U*W)^2-e^2) := by
    nlinarith [mul_pos hpos hJpos]
  by_contra! hcontra
  have hmul := mul_le_mul_of_nonneg_left hcontra hJpos.le
  nlinarith [hid, hpos', hmul]

#print axioms balanced_objective
#print axioms endpoint_strict
#print axioms balance_strict
end SmartR195AdjacentCorner
