import SmartPlanarInverseMatrix
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartMatrixLimit SmartCILAssembly SmartRealCompactness SmartWedgeMinimum SmartCILError SmartCompactSequence SmartLogJetCalculus SmartFundamentalLog SmartTraceCompensation SmartPlanarLegendre SmartPlanarCrossing SmartPlanarGradientChart SmartPlanarGradientInverse SmartPlanarDerivativeCont SmartPlanarInverseMatrix
set_option linter.unusedSectionVars false
namespace SmartPlanarLegendreClosure
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]

/-- The PDE fundamental solution gives its global punctured-plane gradient
inverse without assuming gradient continuity separately, as it follows
from the supplied ordinary directional derivative data. -/
theorem source_global_inverse_from_derivative (sup:SupExists (K:=K))(log exp:K→K)
    (hLog:LogData log)(hLogT:LogTaylor log)(hExp:ExpData log exp)(alpha:K)(ha:0<1+alpha)
    (Phi:V (K:=K) 2→K)(hFund:FundamentalHom log exp alpha Phi)
    (F:Matrix (K:=K) 2→K)(lam Lam:K)(hl:0<lam)
    (hHom:∀Y:Matrix (K:=K) 2,Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y)
    (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
    (G:V (K:=K) 2→V (K:=K) 2)(H:V (K:=K) 2→Matrix (K:=K) 2)
    (hTaylor:∀x,0<dot x x→DirectionalTaylor Phi x (G x) (H x))
    (hD:GradLineDerivative G H)
    (hSym:∀x,0<dot x x→Symmetric (H x))
    (hPDE:∀x,0<dot x x→F (H x)=0):
    ∃I:V (K:=K) 2→V (K:=K) 2,GradientInverse G I :=
  source_global_gradient_inverse sup log exp hLog hLogT hExp alpha ha Phi hFund F lam Lam hl
    hHom hH1 G H hTaylor (derivative_implies_line_cont G H hD) hD hSym hPDE

/-- Ordinary local inverse differentiation and Legendre chain rule, after a
global inverse has been constructed. This is not an assumption of the
desired dual equation or exponent identity. -/
def LocalInverseCalculus (Phi:V (K:=K) 2→K)(G:V (K:=K) 2→V (K:=K) 2)
    (H:V (K:=K) 2→Matrix (K:=K) 2):Prop :=
  ∀I:V (K:=K) 2→V (K:=K) 2,GradientInverse G I→
    ∃B HV:V (K:=K) 2→Matrix (K:=K) 2,
      VecCont (legendreV Phi I) (fun v=>dot v v=1)∧
      (∀z,0<dot z z→matMul2 (H (I (rot z))) (B z)=one2)∧
      (∀z,0<dot z z→HV z=matMul2 (matMul2 (trans2 JMat) (B z)) JMat)

/-- Planar Legendre product identity with the global gradient inverse
proved inside the generic field development. Remaining real analytic
premises are classical C² regularity, local inverse differentiation and
named ASS uniqueness. -/
theorem planar_legendre_automatic_inverse (sup:SupExists (K:=K))(log exp:K→K)
    (hLog:LogData log)(hLogT:LogTaylor log)(hExp:ExpData log exp)(alpha beta:K)(ha:0<1+alpha)
    (Phi Phid:V (K:=K) 2→K)(hFund:FundamentalHom log exp alpha Phi)(hDual:FundamentalHom log exp beta Phid)
    (F:Matrix (K:=K) 2→K)(lam Lam:K)(hl:0<lam)
    (hHom:∀Y:Matrix (K:=K) 2,Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y)
    (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
    (G:V (K:=K) 2→V (K:=K) 2)(H:V (K:=K) 2→Matrix (K:=K) 2)
    (hTaylor:∀x,0<dot x x→DirectionalTaylor Phi x (G x) (H x))
    (hD:GradLineDerivative G H)
    (hSym:∀x,0<dot x x→Symmetric (H x))
    (hPDE:∀x,0<dot x x→F (H x)=0)
    (hLocal:LocalInverseCalculus Phi G H)
    (hASS:∀I (HV:V (K:=K) 2→Matrix (K:=K) 2),GradientInverse G I→
      0<1+betaOf alpha→FundamentalHom log exp (betaOf alpha) (legendreV Phi I)→
      FundamentalBounds (legendreV Phi I)→
      (∀z,0<dot z z→dualOp F (HV z)=0)→
      ∃c d:K,0<c∧∀z,0<dot z z→Phid z=c*legendreV Phi I z+d):
    beta=betaOf alpha∧(1+alpha)*(1+beta)=1∧
      ∃I,GradientInverse G I∧∃c d:K,0<c∧
        (∀z,0<dot z z→Phid z=c*legendreV Phi I z+d)∧(alpha≠0→d=0) := by
  obtain ⟨I,hI⟩:=source_global_inverse_from_derivative sup log exp hLog hLogT hExp alpha ha Phi hFund
    F lam Lam hl hHom hH1 G H hTaylor hD hSym hPDE
  obtain ⟨B,HV,hCont,hChain,hRot⟩:=hLocal I hI
  have hSecond:∀z,0<dot z z→HV z=rotatedInv2 (H (I (rot z))) := by
    intro z hz
    have hrot:0<dot (rot z) (rot z):=by rwa [rot_norm]
    let x:=I (rot z)
    have hx:0<dot x x:=(hI.1 _ hrot).1
    have hRad:=radial_positive_curvature sup log exp hLog hLogT hExp alpha ha Phi hFund x (G x) (H x) hx (hTaylor x hx)
    have hDet:=planar_solution_det_negative F lam Lam hl hHom hH1 (H x) (hSym x hx) (hPDE x hx) x hRad.2.2
    exact rotated_chain_hessian _ _ _ (by grind) (hChain z hz) (hRot z hz)
  have h:=planar_legendre_from_classical_inverse sup log exp hLog hLogT hExp alpha beta ha Phi Phid hFund hDual
    F lam Lam hl hHom hH1 G I H HV hTaylor hSym hPDE hI hCont hSecond (hASS I HV hI)
  obtain ⟨ha',hp,c,d,hc,hAffine,hConst⟩:=h
  exact ⟨ha',hp,I,hI,c,d,hc,hAffine,hConst⟩

#print axioms source_global_inverse_from_derivative
#print axioms planar_legendre_automatic_inverse
end SmartPlanarLegendreClosure
