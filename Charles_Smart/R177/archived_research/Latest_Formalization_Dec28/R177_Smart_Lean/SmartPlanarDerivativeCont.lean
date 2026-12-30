import SmartPlanarGradientInverse
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartMatrixLimit SmartCILAssembly SmartRealCompactness SmartWedgeMinimum SmartCILError SmartCompactSequence SmartLogJetCalculus SmartFundamentalLog SmartTraceCompensation SmartPlanarLegendre SmartPlanarCrossing SmartPlanarRayGeometry SmartPlanarGradientChart SmartPlanarGradientInverse
set_option linter.unusedSectionVars false
namespace SmartPlanarDerivativeCont
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]

noncomputable def maxAbs (b:K):K:=by classical exact if 0≤b then b else -b

theorem derivative_implies_line_cont (G:V (K:=K) 2→V (K:=K) 2)
    (H:V (K:=K) 2→Matrix (K:=K) 2)(hD:GradLineDerivative G H):GradLineCont G := by
  intro x u e hx ε he
  obtain ⟨δ,hδ,hDer⟩:=hD x u e hx 1 (by grind)
  let b:=bilin (H x) e u
  let C:K:=maxAbs b+1
  have hCpos:0<C:=by unfold C maxAbs; split <;> grind
  have hCb: -C+1≤b∧b≤C-1:=by unfold C maxAbs;split <;> grind
  let d:=minK δ (ε*C⁻¹/2)
  have hCi:0<C⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hCpos
  have hεC:=OrderedRing.mul_pos he hCi
  have hd:0<d∧d≤δ∧d≤ε*C⁻¹/2:=by unfold d minK;split <;> grind
  refine ⟨d,hd.1,?_⟩
  intro h hNear
  have hnear:Near h 0 δ:=by unfold Near at *;grind
  obtain ⟨r,hr1,hr2,hr⟩:=hDer h hnear
  have hcan:C*C⁻¹=1:=Field.mul_inv_cancel (by grind)
  have hδC:d*C≤ε/2:=by
    have hh:=OrderedRing.mul_le_mul_of_nonneg_right hd.2.2 (show 0≤C by grind)
    calc
      _≤(ε*C⁻¹/2)*C:=hh
      _=(ε/2)*(C*C⁻¹):=by grind
      _=ε/2:=by rw [hcan];grind
  have hb: -C≤b+r∧b+r≤C:=by grind
  have hprod:-(d*C)≤h*(b+r)∧h*(b+r)≤d*C:=by
    unfold Near at hNear
    by_cases hp:0≤h
    · have h1:=OrderedRing.mul_le_mul_of_nonneg_left hb.1 hp
      have h2:=OrderedRing.mul_le_mul_of_nonneg_left hb.2 hp
      have h3:=OrderedRing.mul_le_mul_of_nonneg_right (show h≤d by grind) (show 0≤C by grind)
      grind
    · have hp':0≤ -h:=by grind
      have h1:=OrderedRing.mul_le_mul_of_nonneg_left hb.1 hp'
      have h2:=OrderedRing.mul_le_mul_of_nonneg_left hb.2 hp'
      have h3:=OrderedRing.mul_le_mul_of_nonneg_right (show -h≤d by grind) (show 0≤C by grind)
      grind
  unfold Near
  change dot (G (addV x (scale h u))) e-dot (G x) e=h*(b+r) at hr
  grind

end SmartPlanarDerivativeCont
