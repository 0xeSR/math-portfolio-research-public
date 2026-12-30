import SmartPlanarRayGeometry
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartMatrixLimit SmartCILAssembly SmartRealCompactness SmartWedgeMinimum SmartCILError SmartCompactSequence SmartLogJetCalculus SmartFundamentalLog SmartTraceCompensation SmartPlanarLegendre SmartPlanarCrossing SmartPlanarRayGeometry
set_option linter.unusedSectionVars false
namespace SmartPlanarGradientChart
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]

def GradLineCont (G:V (K:=K) 2→V (K:=K) 2):Prop :=
  ∀x u e,0<dot x x→∀ε,0<ε→∃δ,0<δ∧∀h,Near h 0 δ→
    Near (dot (G (addV x (scale h u))) e) (dot (G x) e) ε

/-- Directional first derivative of the gradient against any test vector,
with an explicit scalar remainder. This is classical C² input. -/
def GradLineDerivative (G:V (K:=K) 2→V (K:=K) 2)(H:V (K:=K) 2→Matrix (K:=K) 2):Prop :=
  ∀x u e,0<dot x x→∀ε,0<ε→∃δ,0<δ∧∀h,Near h 0 δ→
    ∃r, -ε<r∧r<ε∧dot (G (addV x (scale h u))) e-dot (G x) e=
      h*(bilin (H x) e u+r)

def GradScale (G:V (K:=K) 2→V (K:=K) 2)(power:K→K):Prop :=
  ∀x,0<dot x x→∀c,0<c→G (scale c x)=scale (power c) (G x)

def transverse (G:V (K:=K) 2→V (K:=K) 2)(z:V (K:=K) 2)(t:K):K :=
  dot (G (rayLine z t)) (rot z)

theorem transverse_cont (G:V (K:=K) 2→V (K:=K) 2)(hC:GradLineCont G)
    (z:V (K:=K) 2)(hz:0<dot z z):ScalarCont (transverse G z) := by
  intro t ε he
  obtain ⟨δ,hd,h⟩:=hC (rayLine z t) (rot z) (rot z) (rayLine_nonzero z hz t) ε he
  refine ⟨δ,hd,?_⟩
  intro s hs
  have hnear:Near (s-t) 0 δ:=by unfold Near at *;grind
  have hs':=h (s-t) hnear
  rw [←line_shift,show t+(s-t)=s by grind] at hs'
  exact hs'

theorem radial_cross_zero (G:V (K:=K) 2→V (K:=K) 2)(H:V (K:=K) 2→Matrix (K:=K) 2)
    (power:K→K)(hS:GradScale G power)(hD:GradLineDerivative G H)
    (x e:V (K:=K) 2)(hx:0<dot x x)(hzero:dot (G x) e=0):
    bilin (H x) e x=0 := by
  have hsmall:∀ε,0<ε→∃r,-ε<r∧r<ε∧bilin (H x) e x+r=0:=by
    intro ε he
    obtain ⟨δ,hδ,hder⟩:=hD x x e hx ε he
    let h:K:=δ/2
    have hh:0<h:=by unfold h;grind
    have hnear:Near h 0 δ:=by unfold Near h;grind
    obtain ⟨r,hr1,hr2,hr⟩:=hder h hnear
    rw [radial_shift,hS x hx (1+h) (by grind),dot_scale_left,hzero] at hr
    have hi:h*h⁻¹=1:=Field.mul_inv_cancel (by grind)
    have hc:=congrArg (fun k=>k*h⁻¹) hr
    exact ⟨r,hr1,hr2,by grind⟩
  by_cases hp:0<bilin (H x) e x
  · obtain ⟨r,h1,h2,h3⟩:=hsmall (bilin (H x) e x/2) (by grind)
    grind
  · by_cases hn:bilin (H x) e x<0
    · obtain ⟨r,h1,h2,h3⟩:=hsmall (-bilin (H x) e x/2) (by grind)
      grind
    · grind

theorem transverse_downcross (G:V (K:=K) 2→V (K:=K) 2)(H:V (K:=K) 2→Matrix (K:=K) 2)
    (power:K→K)(hS:GradScale G power)(hD:GradLineDerivative G H)
    (hSym:∀x,0<dot x x→Symmetric (H x))
    (hDet:∀x,0<dot x x→det2 (H x)<0)
    (hRad:∀x,0<dot x x→0<bilin (H x) x x)
    (z:V (K:=K) 2)(hz:0<dot z z):DownCross (transverse G z) := by
  intro t ht
  let x:=rayLine z t
  let j:=rot z
  have hx:0<dot x x:=rayLine_nonzero z hz t
  have hcross:=radial_cross_zero G H power hS hD x j hx ht
  have hcross':bilin (H x) x j=0:=by rw [bilin_symm _ (hSym x hx) _ _,hcross]
  have hb:=negative_transverse (H x) (hSym x hx) (hDet x hx) x j (hRad x hx) hcross'
    (line_det_nonzero z hz t)
  obtain ⟨δ,hδ,hder⟩:=hD x j j hx (-bilin (H x) j j/2) (by grind)
  refine ⟨δ,hδ,?_,?_⟩
  · intro s hs1 hs2
    have hnear:Near (s-t) 0 δ:=by unfold Near;grind
    obtain ⟨r,hr1,hr2,hr⟩:=hder (s-t) hnear
    have hprod:=OrderedRing.mul_pos (show 0< -(s-t) by grind)
      (show 0< -(bilin (H x) j j+r) by grind)
    change dot (G (addV (rayLine z t) (scale (s-t) (rot z)))) (rot z)-
      dot (G (rayLine z t)) (rot z)=(s-t)*(bilin (H x) j j+r) at hr
    rw [←line_shift,show t+(s-t)=s by grind] at hr
    change transverse G z s-transverse G z t=_ at hr
    grind
  · intro s hs1 hs2
    have hnear:Near (s-t) 0 δ:=by unfold Near;grind
    obtain ⟨r,hr1,hr2,hr⟩:=hder (s-t) hnear
    have hprod:=OrderedRing.mul_pos (show 0<s-t by grind)
      (show 0< -(bilin (H x) j j+r) by grind)
    change dot (G (addV (rayLine z t) (scale (s-t) (rot z)))) (rot z)-
      dot (G (rayLine z t)) (rot z)=(s-t)*(bilin (H x) j j+r) at hr
    rw [←line_shift,show t+(s-t)=s by grind] at hr
    change transverse G z s-transverse G z t=_ at hr
    grind

theorem nonzero_from_dot (x y:V (K:=K) 2)(hn:dot x y≠0):0<dot x x:=by
  by_cases h:0<dot x x
  · exact h
  · have hz:=dot_self_zero x (by grind)
    rw [hz,zero_dot_left] at hn
    exact False.elim (hn rfl)

theorem rayLine_scaled (z:V (K:=K) 2)(h:K)(hh:0<h):
    rayLine z h⁻¹=scale h⁻¹ (addV (rot z) (scale h (scale (-1) z))) ∧
    rayLine z (-h⁻¹)=scale h⁻¹ (addV (scale (-1) (rot z)) (scale h (scale (-1) z))) := by
  have hc:h*h⁻¹=1:=Field.mul_inv_cancel (by grind)
  constructor <;> funext i <;> unfold rayLine scale addV <;> grind

theorem transverse_signs (G:V (K:=K) 2→V (K:=K) 2)(power:K→K)
    (hC:GradLineCont G)(hS:GradScale G power)(hPower:∀c,0<c→0<power c)
    (hRad:∀x,0<dot x x→dot (G x) x<0)(z:V (K:=K) 2)(hz:0<dot z z):
    ∃a b:K,a<b∧0<transverse G z a∧transverse G z b<0 := by
  let j:=rot z
  have hj:0<dot j j:=by unfold j;rw [rot_norm];exact hz
  have hminus:0<dot (scale (-1) j) (scale (-1) j):=by
    rw [dot_scale_left,dot_scale];grind
  have hneg:=hRad j hj
  have hpos:0<dot (G (scale (-1) j)) j:=by
    have h:=hRad (scale (-1) j) hminus
    rw [dot_scale] at h;grind
  obtain ⟨δ,hδ,hc⟩:=hC j (scale (-1) z) j hj (-dot (G j) j/2) (by grind)
  obtain ⟨η,hη,hc'⟩:=hC (scale (-1) j) (scale (-1) z) j hminus
    (dot (G (scale (-1) j)) j/2) (by grind)
  let h:K:=δ/2
  let k:K:=η/2
  have hh:0<h:=by unfold h;grind
  have hk:0<k:=by unfold k;grind
  have hi:0<h⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hh
  have hki:0<k⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hk
  let x:=addV j (scale h (scale (-1) z))
  let y:=addV (scale (-1) j) (scale k (scale (-1) z))
  have hxneg:dot (G x) j<0:=by
    have hc0:=hc h (by unfold Near h;grind)
    change Near (dot (G x) j) (dot (G j) j) _ at hc0
    unfold Near at hc0;grind
  have hypos:0<dot (G y) j:=by
    have hc0:=hc' k (by unfold Near k;grind)
    change Near (dot (G y) j) (dot (G (scale (-1) j)) j) _ at hc0
    unfold Near at hc0;grind
  have hx:0<dot x x:=nonzero_from_dot x j (by
    change dot (addV j (scale h (scale (-1) z))) j≠0
    rw [dot2] at hj
    rw [dot2];unfold addV scale j;unfold j at hj;rw [rot0,rot1] at hj ⊢;grind)
  have hy:0<dot y y:=nonzero_from_dot y j (by
    change dot (addV (scale (-1) j) (scale k (scale (-1) z))) j≠0
    rw [dot2] at hj
    rw [dot2];unfold addV scale j;unfold j at hj;rw [rot0,rot1] at hj ⊢;grind)
  refine ⟨-k⁻¹,h⁻¹,by grind,?_,?_⟩
  · unfold transverse
    rw [(rayLine_scaled z k hk).2,hS y hy k⁻¹ hki,dot_scale_left]
    exact OrderedRing.mul_pos (hPower _ hki) hypos
  · unfold transverse
    rw [(rayLine_scaled z h hh).1,hS x hx h⁻¹ hi,dot_scale_left]
    have hp:=OrderedRing.mul_pos (hPower _ hi) (show 0< -dot (G x) j by grind)
    grind

#print axioms transverse_downcross
#print axioms transverse_signs
end SmartPlanarGradientChart
