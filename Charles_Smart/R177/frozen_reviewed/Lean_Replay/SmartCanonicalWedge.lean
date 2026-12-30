import SmartFundamentalLog
namespace SmartCanonicalWedge
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartTraceCompensation SmartMatrixLimit SmartCILError SmartOrthoComplement SmartRealCompactness SmartWedgeMinimum SmartLogJetCalculus SmartFundamentalLog
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def canonicalProj {n:Nat}(x y:V (K:=K) n):Matrix (K:=K) n:=fun i j=>perpPart x y (basis j) i
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem proj_canonical {n l:Nat}(x y:V (K:=K) n)(e:Fin l→V (K:=K) n)
(hSpan:∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u)):
  canonicalProj x y=proj e:=by
 funext i j
 change perpPart x y (basis j) i=sumV (fun k=>e k i*e k j)
 rw[hSpan]
 unfold synthesis
 congr 1;funext k;change dot (e k) (basis j)*e k i=e k i*e k j;rw[dot_basis];grind

def canonicalD {n:Nat}(x y:V (K:=K) n):Matrix (K:=K) n:=
 matAdd (matScale (-1) (outer (dualP x y) (dualP x y))) (matScale (dot (dualP x y) (dualP x y)) (canonicalProj x y))
def canonicalG {n:Nat}(x y:V (K:=K) n):Matrix (K:=K) n:=
 matAdd (matScale (-1) (outer (dualQ x y) (dualQ x y))) (matScale (dot (dualQ x y) (dualQ x y)) (canonicalProj x y))
def canonicalE {n:Nat}(x y:V (K:=K) n):Matrix (K:=K) n:=
 matAdd (matScale (-1) (outer (dualQ x y) (dualP x y))) (matScale (-(dot x y)*(gramW x y)⁻¹) (canonicalProj x y))
def canonicalF {n:Nat}(x y:V (K:=K) n):Matrix (K:=K) n:=fun i j=>canonicalE x y j i
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem canonical_blocks {n l:Nat}(x y:V (K:=K) n)(e:Fin l→V (K:=K) n)
(hSpan:∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u)):
 canonicalD x y=wedgeD x y e∧canonicalE x y=wedgeE x y e∧canonicalF x y=wedgeF x y e∧canonicalG x y=wedgeG x y e:=by
 have h:=proj_canonical x y e hSpan
 unfold canonicalF wedgeF
 unfold canonicalD canonicalE canonicalG wedgeD wedgeE wedgeG
 rw[h]
 exact ⟨rfl,rfl,rfl,rfl⟩
theorem canonical_hessian {l:Nat}(sup:SupExists (K:=K))(x y u v:V (K:=K) (l+2))(hW:0<gramW x y):
 Hess x y u v=bilin (canonicalD x y) u u+bilin (canonicalE x y) u v+
 bilin (canonicalF x y) v u+bilin (canonicalG x y) v v:=by
 obtain ⟨e,hE,hxy,hSpan⟩:=orthonormal_complement x y hW (roots_from_sup sup)
 obtain ⟨hD,hE',hF,hG⟩:=canonical_blocks x y e hSpan
 rw[hD,hE',hF,hG]
 exact actual_wedge_blocks x y u v hW e hE hSpan
local instance:NatCast K:=Semiring.natCast
theorem source_scaling_exponents_canonical {l:Nat}(sup:SupExists (K:=K))
 (Phi Phid:V (K:=K) (l+2)→K)(log exp:K→K)(hLog:LogData log)(hExp:ExpData log exp)
 (alpha beta:K)(hPhiH:FundamentalHom log exp alpha Phi)(hPhidH:FundamentalHom log exp beta Phid)
 (hPhi:VecCont Phi (fun v=>dot v v=1))(hPhid:VecCont Phid (fun v=>dot v v=1))
 (F:Matrix (K:=K) (l+2)→K)(lam Lam:K)(hl:0<lam)(hLe:lam≤Lam)
 (hHom:∀Y:Matrix (K:=K) (l+2),Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y)
 (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (Smooth:(V (K:=K) (l+2)→K)→Prop)
 (hSmoothψ:∀φ,Smooth φ→Smooth (fun z=>psi exp alpha (φ z)))
 (hSmoothχ:∀φ,Smooth φ→Smooth (fun z=>psi exp beta (φ z)))
 (hVisc:UpperOperator F Phi Smooth)(hDualVisc:UpperOperator (dualOp F) Phid Smooth)
 (hCIL:let L:=logarithmic log alpha Phi;let M:=logarithmic log beta Phid;
    ∀x y:V (K:=K) (l+2),0<gramW x y→
    (∀u v,0<gramW u v→wedgeEnergy L M log x y≤wedgeEnergy L M log u v)→
    ∀eps:K,0<eps→∃X Y:Matrix (K:=K) (l+2),
    closedLowerJet L Smooth (dualP x y) X∧closedLowerJet M Smooth (dualQ x y) Y∧
    ∀u v,Hess x y u v≤bilin X u u+bilin Y v v+
         eps*blockError (canonicalD x y) (canonicalE x y) (canonicalF x y) (canonicalG x y) u v):
 0<1+alpha-(l:K)*lam/Lam∧0<1+beta-(l:K)*lam/Lam∧
 1≤(1+alpha-(l:K)*lam/Lam)*(1+beta-(l:K)*lam/Lam):=by
 apply source_scaling_exponents sup Phi Phid log exp hLog hExp alpha beta hPhiH hPhidH hPhi hPhid F lam Lam hl hLe hHom hH1 Smooth hSmoothψ hSmoothχ hVisc hDualVisc
 intro _ _ x y hW hMin eps he
 obtain ⟨X,Y,hX,hY,hB⟩:=hCIL x y hW hMin eps he
 refine ⟨X,Y,hX,hY,?_⟩
 intro e _ _ hSpan u v
 obtain ⟨hD,hE',hF,hG⟩:=canonical_blocks x y e hSpan
 rw[←hD,←hE',←hF,←hG]
 exact hB u v
end SmartCanonicalWedge
#print axioms SmartCanonicalWedge.source_scaling_exponents_canonical

#print axioms SmartCanonicalWedge.proj_canonical
#print axioms SmartCanonicalWedge.canonical_blocks
#print axioms SmartCanonicalWedge.canonical_hessian
