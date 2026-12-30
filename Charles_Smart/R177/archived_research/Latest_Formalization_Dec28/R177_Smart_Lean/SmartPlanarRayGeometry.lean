import SmartPlanarCrossing
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartMatrixLimit SmartCILAssembly SmartRealCompactness SmartWedgeMinimum SmartCILError SmartCompactSequence SmartLogJetCalculus SmartFundamentalLog SmartTraceCompensation SmartPlanarLegendre SmartPlanarCrossing
set_option linter.unusedSectionVars false
namespace SmartPlanarRayGeometry
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]

theorem dot2 (u v:V (K:=K) 2):dot u v=u 0*v 0+u 1*v 1 := by
  unfold dot; simp only [sumV]
  change 0+u 0*v 0+u 1*v 1=_
  grind

theorem rot0 (z:V (K:=K) 2):rot z 0= -z 1:=rfl
theorem rot1 (z:V (K:=K) 2):rot z 1=z 0:=rfl

theorem rot_orth (z:V (K:=K) 2):dot z (rot z)=0:=by rw [dot2,rot0,rot1];grind

def detVec (x y:V (K:=K) 2):K:=x 0*y 1-x 1*y 0

theorem det_rot (x y:V (K:=K) 2):detVec x (rot y)=dot x y:=by
  rw [dot2];unfold detVec;rw [rot0,rot1];grind

theorem plane_expand (z x:V (K:=K) 2):
    scale (dot z z) x=addV (scale (dot x z) z) (scale (dot x (rot z)) (rot z)) := by
  funext i
  refine Fin.lastCases (motive:=fun i=>scale (dot z z) x i=addV (scale (dot x z) z) (scale (dot x (rot z)) (rot z)) i) ?_ ?_ i
  · change (dot z z)*x 1=dot x z*z 1+dot x (rot z)*rot z 1
    rw [dot2,dot2,dot2,rot0,rot1];grind
  · intro i
    have hi:i=0:=by apply Fin.ext;have :=i.isLt;omega
    subst i
    change (dot z z)*x 0=dot x z*z 0+dot x (rot z)*rot z 0
    rw [dot2,dot2,dot2,rot0,rot1];grind

theorem plane_comparable (z x y:V (K:=K) 2)(hz:0<dot z z)
    (h1:dot x z=dot y z)(h2:dot x (rot z)=dot y (rot z)):x=y := by
  have hx:=plane_expand z x
  have hy:=plane_expand z y
  rw [h1,h2] at hx
  have he:=hx.trans hy.symm
  have hcan:(dot z z)*(dot z z)⁻¹=1:=Field.mul_inv_cancel (by grind)
  funext i
  have hh:=congrArg (fun v=>v i) he
  change dot z z*x i=dot z z*y i at hh
  have hhh:=congrArg (fun k=>(dot z z)⁻¹*k) hh
  grind

def rayLine (z:V (K:=K) 2)(t:K):V (K:=K) 2 :=
  addV (scale (-1) z) (scale t (rot z))

theorem rayLine_dot (z:V (K:=K) 2)(t:K):
    dot (rayLine z t) z= -dot z z ∧ dot (rayLine z t) (rot z)=t*dot z z := by
  rcases z with z
  unfold rayLine
  constructor
  · rw [dot2,dot2];unfold addV scale;rw [rot0,rot1];grind
  · rw [dot2,dot2];unfold addV scale;rw [rot0,rot1];grind

theorem rayLine_nonzero (z:V (K:=K) 2)(hz:0<dot z z)(t:K):
    0<dot (rayLine z t) (rayLine z t) := by
  by_cases h:0<dot (rayLine z t) (rayLine z t)
  · exact h
  · have h0:=dot_self_zero (rayLine z t) (by grind)
    have hd:=(rayLine_dot z t).1
    rw [h0,zero_dot_left] at hd
    grind

theorem line_det_nonzero (z:V (K:=K) 2)(hz:0<dot z z)(t:K):
    detVec (rayLine z t) (rot z)≠0:=by rw [det_rot,(rayLine_dot z t).1];grind

theorem line_unique (z:V (K:=K) 2)(hz:0<dot z z)(t s:K)(h:rayLine z t=rayLine z s):t=s:=by
  have h1:=congrArg (fun x=>dot x (rot z)) h
  rw [(rayLine_dot z t).2,(rayLine_dot z s).2] at h1
  have hcan:dot z z*(dot z z)⁻¹=1:=Field.mul_inv_cancel (by grind)
  have h2:=congrArg (fun x=>x*(dot z z)⁻¹) h1
  grind

theorem line_shift (z:V (K:=K) 2)(t h:K):
    rayLine z (t+h)=addV (rayLine z t) (scale h (rot z)):=by
  funext i;unfold rayLine addV scale;grind

theorem radial_shift (x:V (K:=K) 2)(h:K):
    addV x (scale h x)=scale (1+h) x:=by funext i;unfold addV scale;grind

theorem to_line (z x:V (K:=K) 2)(hz:0<dot z z)(hneg:dot x z<0):
    ∃c t:K,0<c∧x=scale c (rayLine z t) := by
  let c:=(-dot x z)*(dot z z)⁻¹
  have hdpos:0<(dot z z)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hz
  have hc:0<c:=by unfold c;exact OrderedRing.mul_pos (by grind) hdpos
  have hD:dot z z*(dot z z)⁻¹=1:=Field.mul_inv_cancel (by grind)
  have hC:c*c⁻¹=1:=Field.mul_inv_cancel (by grind)
  let t:K:=dot x (rot z)*(c⁻¹*(dot z z)⁻¹)
  refine ⟨c,t,hc,?_⟩
  apply plane_comparable z x _ hz
  · rw [dot_scale_left,(rayLine_dot z t).1]
    unfold c;grind
  · rw [dot_scale_left,(rayLine_dot z t).2]
    unfold t;grind

theorem zero_transverse_parallel (z x g:V (K:=K) 2)(hz:0<dot z z)
    (hx:dot x z= -dot z z)(htrans:dot g (rot z)=0)(hneg:dot g x<0):
    ∃c:K,0<c∧g=scale c z := by
  let c:=dot g z*(dot z z)⁻¹
  have hD:dot z z*(dot z z)⁻¹=1:=Field.mul_inv_cancel (by grind)
  have he:g=scale c z:=by
    apply plane_comparable z g _ hz
    · rw [dot_scale_left];unfold c;grind
    · rw [dot_scale_left,rot_orth,htrans];grind
  have h1:=hneg
  rw [he,dot_scale_left,dot_symm z x,hx] at h1
  have hc:0<c:=by
    by_cases h:0<c
    · exact h
    · have hh:=OrderedRing.mul_nonneg (show 0≤ -c by grind) (show 0≤dot z z by grind)
      grind
  exact ⟨c,hc,he⟩

theorem cross_bilin2 (A:Matrix (K:=K) 2)(u v:V (K:=K) 2):
    bilin A u v=A 0 0*u 0*v 0+A 0 1*u 0*v 1+A 1 0*u 1*v 0+A 1 1*u 1*v 1 := by
  rw [bilin_expansion]
  simp only [sumV]
  change (0+(0+u 0*A 0 0*v 0+u 0*A 0 1*v 1))+(0+u 1*A 1 0*v 0+u 1*A 1 1*v 1)=_
  grind

theorem det_bilin_identity (A:Matrix (K:=K) 2)(hA:Symmetric A)(x y:V (K:=K) 2):
    bilin A x x * bilin A y y - bilin A x y * bilin A x y =
      det2 A*(detVec x y*detVec x y) := by
  rw [cross_bilin2,cross_bilin2,cross_bilin2]
  unfold det2 detVec
  have hs:=hA 0 1
  rw [←hs];grind

theorem negative_transverse (A:Matrix (K:=K) 2)(hA:Symmetric A)(hd:det2 A<0)
    (x y:V (K:=K) 2)(hx:0<bilin A x x)(hcross:bilin A x y=0)(hne:detVec x y≠0):
    bilin A y y<0 := by
  have he:=det_bilin_identity A hA x y
  rw [hcross] at he
  have hd2:0<detVec x y*detVec x y:=by
    by_cases h:0<detVec x y
    · exact OrderedRing.mul_pos h h
    · have hn:0< -detVec x y:=by grind
      have hh:=OrderedRing.mul_pos hn hn
      grind
  have hn:=OrderedRing.mul_pos (show 0< -det2 A by grind) hd2
  by_cases h:bilin A y y<0
  · exact h
  · have hh:=OrderedRing.mul_nonneg (show 0≤bilin A x x by grind) (show 0≤bilin A y y by grind)
    grind

#print axioms to_line
#print axioms zero_transverse_parallel
#print axioms negative_transverse
end SmartPlanarRayGeometry
