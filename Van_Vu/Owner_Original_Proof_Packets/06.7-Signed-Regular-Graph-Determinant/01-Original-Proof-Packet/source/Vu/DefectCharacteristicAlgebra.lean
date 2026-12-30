import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Exact weighted drift/variance to characteristic ODE algebra

The alternate-matching phase correction contributes half the naive
variance term. This finite identity verifies that deterministic bridge. No graph moment hypothesis is
asserted in this file.
-/

namespace Vu.DefectCharacteristicAlgebra

/-- Write t=i u/s, v=u²/s², k=κ/(2N), b=κ₀/(Nη). The weighted
drift is k E(FX')-t b φ/4+e₁, variance b φ+e₂. Exact stationarity
leaves v b φ/4, not v b φ/2, in the derivative. -/
theorem characteristic_stationarity
    (t v k b φ dφ Xdrift Δdrift Δvariance e1 e2 e3 : ℂ)
    (ht : t^2 = -v)
    (hφ : dφ = t*Xdrift)
    (hd : Δdrift = k*Xdrift-t*b*φ/4+e1)
    (hv : Δvariance = b*φ+e2)
    (hs : 0 = t*Δdrift-v/2*Δvariance+e3) :
    k*dφ = v*b*φ/4-(t*e1-v/2*e2+e3) := by
  have hstation : t*Δdrift = v/2*Δvariance-e3 := by
    calc
      _ = (t*Δdrift-v/2*Δvariance+e3)+v/2*Δvariance-e3 := by ring
      _ = _ := by rw [← hs]; ring
  have hd' : k*Xdrift = Δdrift+t*b*φ/4-e1 := by rw [hd]; ring
  calc
    _ = t*(k*Xdrift) := by rw [hφ]; ring
    _ = t*Δdrift+t^2*b*φ/4-t*e1 := by rw [hd']; ring
    _ = _ := by rw [hstation,ht,hv]; ring

#print axioms characteristic_stationarity

end Vu.DefectCharacteristicAlgebra
