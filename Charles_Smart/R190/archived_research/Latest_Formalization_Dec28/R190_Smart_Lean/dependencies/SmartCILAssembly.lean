import SmartOrthoComplement
namespace SmartCILAssembly
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartTraceCompensation SmartMatrixLimit SmartCILError SmartCovarianceRealization SmartOrthoComplement
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast

theorem dual_energy_positive {n:Nat}(x y:V (K:=K) n)(hW:0<gramW x y)(A:Matrix (K:=K) n)
 (lam Lam:K)(hl:0<lam)(hA:Elliptic lam Lam A):
 0<bilin A (dualP x y) (dualP x y)∧0<bilin A (dualQ x y) (dualQ x y):=by
 obtain ⟨hp,hq⟩:=positive_dual_norm x y hW
 exact ⟨Std.lt_of_lt_of_le (OrderedRing.mul_pos hl hp) (hA.2 _).1,
        Std.lt_of_lt_of_le (OrderedRing.mul_pos hl hq) (hA.2 _).1⟩

theorem root_positive (roots:RootExists (K:=K))(a:K)(ha:0<a):∃r:K,0<r∧r*r=a:=by
 obtain ⟨r,hr,hr2⟩:=roots a (by exact Std.le_of_lt ha)
 have hr':0<r:=by
   by_cases hh:r=0
   · rw[hh] at hr2;grind
   · grind
 exact ⟨r,hr',hr2⟩

-- End-to-end finite-dimensional algebra/limit chain. Actual CIL matrices
-- and a coordinatewise convergent simultaneous elliptic subsequence are
-- the remaining real PDE / compactness inputs.
theorem actual_exponents_from_CIL_sequence {l:Nat}
 (x y:V (K:=K) (l+2))(hW:0<gramW x y)(roots:RootExists (K:=K))
 (As:Nat→Matrix (K:=K) (l+2))(A:Matrix (K:=K) (l+2))
 (hA:∀i j,Conv (fun k=>As k i j) (A i j))
 (lam Lam alpha beta:K)(hl:0<lam)(hL:lam≤Lam)
 (hEll:∀k,Elliptic lam Lam (As k))
 (eps:Nat→K)(hEps:Conv eps 0)(hEps0:∀k,0≤eps k)
 (hCIL:∀(e:Fin l→V (K:=K) (l+2)),Orthonormal e→
    (∀i,dot (e i) x=0∧dot (e i) y=0)→
    (∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u))→
    ∀k,∃X Y:Matrix (K:=K) (l+2),
      (∀u v,Hess x y u v≤bilin X u u+bilin Y v v+
         eps k*blockError (wedgeD x y e) (wedgeE x y e) (wedgeF x y e) (wedgeG x y e) u v)∧
      tracePair X (As k)≤alpha*bilin (As k) (dualP x y) (dualP x y)∧
      tracePair Y (As k)≤beta*bilin (As k) (dualQ x y) (dualQ x y)):
 0<1+alpha-(l:K)*lam/Lam∧0<1+beta-(l:K)*lam/Lam∧
 1≤(1+alpha-(l:K)*lam/Lam)*(1+beta-(l:K)*lam/Lam):=by
 obtain ⟨e,hE,hOrtho,hSpan⟩:=orthonormal_complement x y hW roots
 have hElA:=conv_matrix_elliptic As A lam Lam hA hEll
 let p:=dualP x y
 let q:=dualQ x y
 obtain ⟨hrp,hsp⟩:=dual_energy_positive x y hW A lam Lam hl hElA
 obtain ⟨r,hr,hr2⟩:=root_positive roots (bilin A p p) hrp
 obtain ⟨s,hs,hs2⟩:=root_positive roots (bilin A q q) hsp
 have hR:∀k,∃r:K,0<r∧r*r=bilin (As k) p p:=fun k=>root_positive roots _ (dual_energy_positive x y hW (As k) lam Lam hl (hEll k)).1
 have hS:∀k,∃s:K,0<s∧s*s=bilin (As k) q q:=fun k=>root_positive roots _ (dual_energy_positive x y hW (As k) lam Lam hl (hEll k)).2
 let rs:Nat→K:=fun k=>Classical.choose (hR k)
 let ss:Nat→K:=fun k=>Classical.choose (hS k)
 have hrs:∀k,0<rs k∧rs k*rs k=bilin (As k) p p:=fun k=>Classical.choose_spec (hR k)
 have hss:∀k,0<ss k∧ss k*ss k=bilin (As k) q q:=fun k=>Classical.choose_spec (hS k)
 apply actual_exponents_from_limit x y hW e hE hOrtho hSpan A lam Lam alpha beta r s hl hL hElA hr hs hr2 hs2 roots
 intro t ht
 apply limiting_viscosity_pair_actual_wedge x y hW e hE hSpan As A hA lam Lam hEll t alpha beta r s hr hs rs ss eps
   (fun k=>Std.le_of_lt (hrs k).1) (fun k=>Std.le_of_lt (hss k).1) hr2 hs2 (fun k=>(hrs k).2) (fun k=>(hss k).2) hEps hEps0
 intro k
 obtain ⟨X,Y,hblock,hX,hY⟩:=hCIL e hE hOrtho hSpan k
 have hPSD:=elliptic_psd lam Lam (Std.le_of_lt hl) (As k) (hEll k)
 obtain ⟨m,w,U,Vv,hw,hU,hV,hUV⟩:=rank_one_realization (As k) hPSD p q t (rs k) (ss k) (hrs k).1 (hss k).1 (hrs k).2 (hss k).2 roots
 exact ⟨m,w,U,Vv,X,Y,hw,fun ω=>hblock (U ω) (Vv ω),hU,hV,hUV,hX,hY⟩

end SmartCILAssembly
#print axioms SmartCILAssembly.dual_energy_positive
#print axioms SmartCILAssembly.root_positive
#print axioms SmartCILAssembly.actual_exponents_from_CIL_sequence
