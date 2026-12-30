import SmartPlanarGradientChart
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartMatrixLimit SmartCILAssembly SmartRealCompactness SmartWedgeMinimum SmartCILError SmartCompactSequence SmartLogJetCalculus SmartFundamentalLog SmartTraceCompensation SmartPlanarLegendre SmartPlanarCrossing SmartPlanarRayGeometry SmartPlanarGradientChart
set_option linter.unusedSectionVars false
namespace SmartPlanarGradientInverse
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]

def PositivePower (power:K→K):Prop :=
  (∀c,0<c→0<power c)∧
  (∀c d,0<c→0<d→power c=power d→c=d)∧
  (∀c,0<c→∃s,0<s∧power s=c)

theorem scale_comp2 (a b:K)(x:V (K:=K) 2):scale a (scale b x)=scale (a*b) x:=by
  funext i;unfold scale;grind

theorem scale_one2 (x:V (K:=K) 2):scale 1 x=x:=by funext i;unfold scale;grind

theorem scale_nonzero2 (x:V (K:=K) 2)(hx:0<dot x x)(s:K)(hs:0<s):
    0<dot (scale s x) (scale s x):=by
  rw [dot_scale_left,dot_scale];exact OrderedRing.mul_pos hs (OrderedRing.mul_pos hs hx)

theorem scalar_scale_unique (x:V (K:=K) 2)(hx:0<dot x x)(a b:K)
    (h:scale a x=scale b x):a=b := by
  have he:=congrArg (fun z=>dot z x) h
  rw [dot_scale_left,dot_scale_left] at he
  have hcan:dot x x*(dot x x)⁻¹=1:=Field.mul_inv_cancel (by grind)
  have hh:=congrArg (fun k=>k*(dot x x)⁻¹) he
  grind

theorem gradient_ray_unique (G:V (K:=K) 2→V (K:=K) 2)
    (power:K→K)(hS:GradScale G power)(hPower:PositivePower power)
    (hRad:∀x,0<dot x x→dot (G x) x<0)
    (z:V (K:=K) 2)(hz:0<dot z z)
    (hRoot:∀t s,transverse G z t=0→transverse G z s=0→t=s)
    (x y:V (K:=K) 2)(hx:0<dot x x)(hy:0<dot y y)(hgx:G x=z)(hgy:G y=z):
    x=y := by
  have hnx:=hRad x hx
  rw [hgx,dot_symm z x] at hnx
  have hny:=hRad y hy
  rw [hgy,dot_symm z y] at hny
  obtain ⟨c,t,hc,hxeq⟩:=to_line z x hz hnx
  obtain ⟨d,s,hd,hyeq⟩:=to_line z y hz hny
  have hxt:=rayLine_nonzero z hz t
  have hys:=rayLine_nonzero z hz s
  have hGx:scale (power c) (G (rayLine z t))=z:=by rw [←hS _ hxt c hc,←hxeq,hgx]
  have hGy:scale (power d) (G (rayLine z s))=z:=by rw [←hS _ hys d hd,←hyeq,hgy]
  have hroot1:transverse G z t=0:=by
    have hh:=congrArg (fun w=>dot w (rot z)) hGx
    rw [dot_scale_left,rot_orth] at hh
    change power c*transverse G z t=0 at hh
    have hi:power c*(power c)⁻¹=1:=Field.mul_inv_cancel (by have:=hPower.1 c hc;grind)
    have hhh:=congrArg (fun w=>w*(power c)⁻¹) hh
    grind
  have hroot2:transverse G z s=0:=by
    have hh:=congrArg (fun w=>dot w (rot z)) hGy
    rw [dot_scale_left,rot_orth] at hh
    change power d*transverse G z s=0 at hh
    have hi:power d*(power d)⁻¹=1:=Field.mul_inv_cancel (by have:=hPower.1 d hd;grind)
    have hhh:=congrArg (fun w=>w*(power d)⁻¹) hh
    grind
  have he:=hRoot t s hroot1 hroot2
  subst s
  have hGn:0<dot (G (rayLine z t)) (G (rayLine z t)):=nonzero_from_dot _ (rayLine z t) (by
    have hh:=hRad (rayLine z t) hxt;grind)
  have hpc:=scalar_scale_unique _ hGn _ _ (hGx.trans hGy.symm)
  have hcd:=hPower.2.1 c d hc hd hpc
  subst d
  exact hxeq.trans hyeq.symm

theorem gradient_ray_exists (G:V (K:=K) 2→V (K:=K) 2)
    (power:K→K)(hS:GradScale G power)(hPower:PositivePower power)
    (hRad:∀x,0<dot x x→dot (G x) x<0)
    (z:V (K:=K) 2)(hz:0<dot z z)(t:K)(ht:transverse G z t=0):
    ∃x,0<dot x x∧G x=z := by
  let x:=rayLine z t
  have hx:0<dot x x:=rayLine_nonzero z hz t
  obtain ⟨c,hc,hG⟩:=zero_transverse_parallel z x (G x) hz (rayLine_dot z t).1 ht (hRad x hx)
  obtain ⟨s,hs,hps⟩:=hPower.2.2 c⁻¹ (Field.IsOrdered.inv_pos_iff.mpr hc)
  refine ⟨scale s x,scale_nonzero2 x hx s hs,?_⟩
  rw [hS x hx s hs,hG,hps,scale_comp2]
  have hcan:c*c⁻¹=1:=Field.mul_inv_cancel (by grind)
  rw [show c⁻¹*c=1 by grind,scale_one2]

theorem global_gradient_inverse (sup:SupExists (K:=K))
    (G:V (K:=K) 2→V (K:=K) 2)(H:V (K:=K) 2→Matrix (K:=K) 2)
    (power:K→K)(hS:GradScale G power)(hPower:PositivePower power)
    (hC:GradLineCont G)(hD:GradLineDerivative G H)
    (hRad:∀x,0<dot x x→dot (G x) x<0∧0<bilin (H x) x x)
    (hSym:∀x,0<dot x x→Symmetric (H x))
    (hDet:∀x,0<dot x x→det2 (H x)<0):
    ∃I:V (K:=K) 2→V (K:=K) 2,GradientInverse G I := by
  have hRoot:∀z,0<dot z z→∃t,transverse G z t=0∧∀s,transverse G z s=0→s=t:=by
    intro z hz
    have hc:=transverse_cont G hC z hz
    have hd:=transverse_downcross G H power hS hD hSym hDet (fun x hx=>(hRad x hx).2) z hz
    obtain ⟨a,b,hab,ha,hb⟩:=transverse_signs G power hC hS hPower.1 (fun x hx=>(hRad x hx).1) z hz
    obtain ⟨t,_,_,ht,_⟩:=sup_positive_zero sup _ hc a b hab ha hb
    exact ⟨t,ht,fun s hs=>unique_downcross sup _ hc hd s t hs ht⟩
  have hSurj:∀z,0<dot z z→∃x,0<dot x x∧G x=z:=by
    intro z hz
    obtain ⟨t,ht,_⟩:=hRoot z hz
    exact gradient_ray_exists G power hS hPower (fun x hx=>(hRad x hx).1) z hz t ht
  have hInj:∀x y,0<dot x x→0<dot y y→G x=G y→x=y:=by
    intro x y hx hy hxy
    let z:=G x
    have hz:0<dot z z:=nonzero_from_dot z x (by have hh:=(hRad x hx).1;change dot (G x) x≠0;grind)
    obtain ⟨t,ht,hUnique⟩:=hRoot z hz
    exact gradient_ray_unique G power hS hPower (fun x hx=>(hRad x hx).1) z hz
      (fun t s ht hs=>(hUnique t ht).trans (hUnique s hs).symm) x y hx hy rfl hxy.symm
  classical
  let I:V (K:=K) 2→V (K:=K) 2:=fun z=>if hz:0<dot z z then Classical.choose (hSurj z hz) else zeroV
  refine ⟨I,?_,hInj⟩
  intro z hz
  unfold I
  rw [dif_pos hz]
  exact Classical.choose_spec (hSurj z hz)

theorem power_exp_positive (log exp:K→K)(hExp:ExpData log exp)(alpha:K)(ha:0<1+alpha):
    PositivePower (fun c=>exp (-(alpha+1)*log c)) := by
  refine ⟨fun c _=>hExp.1 _,?_,?_⟩
  · intro c d hc hd h
    have hh:=congrArg log h
    rw [hExp.2.2.1,hExp.2.2.1] at hh
    have hcan:(alpha+1)*(alpha+1)⁻¹=1:=Field.mul_inv_cancel (by grind)
    have hlog:=congrArg (fun k=>k*(alpha+1)⁻¹) hh
    have he:log c=log d:=by grind
    have h1:=congrArg exp he
    rwa [hExp.2.2.2.1 c hc,hExp.2.2.2.1 d hd] at h1
  · intro c hc
    let s:=exp (-log c*(alpha+1)⁻¹)
    refine ⟨s,hExp.1 _,?_⟩
    have hcan:(alpha+1)*(alpha+1)⁻¹=1:=Field.mul_inv_cancel (by grind)
    unfold s
    change exp (-(alpha+1)*log (exp (-log c*(alpha+1)⁻¹)))=c
    rw [hExp.2.2.1,show -(alpha+1)*(-log c*(alpha+1)⁻¹)=log c by grind]
    exact hExp.2.2.2.1 c hc

/-- Classical planar fundamental solutions have a global punctured-plane
gradient inverse. Only standard gradient line continuity/derivative data
are assumed beyond the previously verified source analytic interfaces. -/
theorem source_global_gradient_inverse (sup:SupExists (K:=K))(log exp:K→K)
    (hLog:LogData log)(hLogT:LogTaylor log)(hExp:ExpData log exp)(alpha:K)(ha:0<1+alpha)
    (Phi:V (K:=K) 2→K)(hFund:FundamentalHom log exp alpha Phi)
    (F:Matrix (K:=K) 2→K)(lam Lam:K)(hl:0<lam)
    (hHom:∀Y:Matrix (K:=K) 2,Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y)
    (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
    (G:V (K:=K) 2→V (K:=K) 2)(H:V (K:=K) 2→Matrix (K:=K) 2)
    (hTaylor:∀x,0<dot x x→DirectionalTaylor Phi x (G x) (H x))
    (hC:GradLineCont G)(hD:GradLineDerivative G H)
    (hSym:∀x,0<dot x x→Symmetric (H x))
    (hPDE:∀x,0<dot x x→F (H x)=0):
    ∃I:V (K:=K) 2→V (K:=K) 2,GradientInverse G I := by
  have hS:GradScale G (fun c=>exp (-(alpha+1)*log c)):=by
    intro x hx c hc;exact gradient_homogeneity sup log exp hLog hExp alpha Phi hFund G H hTaylor x hx c hc
  have hRad:∀x,0<dot x x→dot (G x) x<0∧0<bilin (H x) x x:=by
    intro x hx
    have hh:=radial_positive_curvature sup log exp hLog hLogT hExp alpha ha Phi hFund x (G x) (H x) hx (hTaylor x hx)
    exact ⟨hh.1,hh.2.2⟩
  have hDet:∀x,0<dot x x→det2 (H x)<0:=by
    intro x hx
    exact planar_solution_det_negative F lam Lam hl hHom hH1 (H x) (hSym x hx) (hPDE x hx) x (hRad x hx).2
  exact global_gradient_inverse sup G H _ hS (power_exp_positive log exp hExp alpha ha) hC hD hRad hSym hDet

#print axioms global_gradient_inverse
#print axioms source_global_gradient_inverse
end SmartPlanarGradientInverse
