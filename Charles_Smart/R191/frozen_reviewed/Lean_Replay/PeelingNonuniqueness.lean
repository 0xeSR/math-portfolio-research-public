import PeelingActualTests
import PeelingSlowFront
namespace PeelingNonuniqueness
open Lean.Grind SmartPeeling LayeredPeeling PeelingFastBarrier PeelingChargeBudget PeelingActualTests PeelingSlowFront
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
def ContOn (u:PointFun K)(D:K→K→Prop):Prop:=
 ∀x y,D x y→∀e:K,0<e→∃r:K,0<r∧∀x' y',D x' y'→absK (x'-x)<r→absK (y'-y)<r→absK (u x' y'-u x y)<e
def QC (u:PointFun K):Prop:=
 ∀x y X Y t c:K,sqClosed x y→sqClosed X Y→0≤t→t≤1→c≤u x y→c≤u X Y→c≤u ((1-t)*x+t*X) ((1-t)*y+t*Y)
structure Solution (rho:K→K)(u:PointFun K):Prop where
 sub:ActualSubsol u (fun _ y=>rho y) sqOpen
 super:ActualSupsol u (fun _ y=>rho y) sqOpen
 cont:ContOn u sqClosed
 nonneg:∀x y,sqClosed x y→0≤u x y
 bd:∀x y,sqClosed x y→¬sqOpen x y→u x y=0
 qc:QC u
def UniformDensity (f:Nat→K→K)(rho:K→K):Prop:=
 ∀e:K,0<e→∃N:Nat,∀n≥N,∀y,absK (f n y-rho y)<e
def UniformMap (u:Nat→PointFun K)(v:PointFun K):Prop:=
 ∀e:K,0<e→∃N:Nat,∀n≥N,∀x y,sqClosed x y→absK (u n x y-v x y)<e
def ContDensity (rho:K→K):Prop:=
 ∀y e:K,0<e→∃r:K,0<r∧∀z,absK (z-y)<r→absK (rho z-rho y)<e
-- Standard analytic input: existence of positive-density solutions with a common regularity class,
-- and compactness plus viscosity stability for this class.
structure AnalyticData (reg:PointFun K→Prop):Prop where
 positive:∀rho:K→K,ContDensity rho→(∀y,0<rho y∧rho y≤2)→∃u,reg u∧Solution rho u
 limit:∀f:Nat→K→K,∀u:Nat→PointFun K,∀rho:K→K,
   (∀n,reg (u n)∧Solution (f n) (u n))→UniformDensity f rho→
   ∃v,∃idx:Nat→Nat,(∀n,n≤idx n)∧UniformMap (fun n=>u (idx n)) v∧reg v∧Solution rho v
-- Nonnegative solve is a consequence, not a separate existence axiom.
theorem nonnegative_solve (reg:PointFun K→Prop)(A:AnalyticData reg)(rho:K→K)(δ:Nat→K)
 (hC:ContDensity rho)(hR:∀y,0≤rho y∧rho y≤1)
 (hδ:∀n:Nat,0<δ n∧δ n≤1)
 (hDecay:∀e:K,0<e→∃N:Nat,∀n≥N,δ n<e):
 ∃u,reg u∧Solution rho u:=by
 classical
 let f:Nat→K→K:=fun n y=>rho y+δ n
 have hs:∀n:Nat,∃u,reg u∧Solution (f n) u:=by
   intro n
   apply A.positive
   · intro y e he
     obtain ⟨r,hr,h⟩:=hC y e he
     refine ⟨r,hr,?_⟩
     intro z hz
     have hEq:f n z-f n y=rho z-rho y:=by dsimp[f];grind
     rw[hEq]
     exact h z hz
   · intro y
     have h:=hR y
     have hD:=hδ n
     dsimp[f]
     grind
 let u:Nat→PointFun K:=fun n=>Classical.choose (hs n)
 have hu:∀n,reg (u n)∧Solution (f n) (u n):=fun n=>Classical.choose_spec (hs n)
 have hf:UniformDensity f rho:=by
   intro e he
   obtain ⟨N,hN⟩:=hDecay e he
   refine ⟨N,?_⟩
   intro n hn y
   have h0:0≤δ n:=by have:=hδ n;grind
   have h1:=hN n hn
   have hEq:f n y-rho y=δ n:=by dsimp[f];grind
   rw[hEq,absK,if_pos h0]
   exact h1
 obtain ⟨v,idx,hI,hU,hReg,hS⟩:=A.limit f u rho hu hf
 exact ⟨v,hReg,hS⟩

theorem upper_survives (u:Nat→PointFun K)(v:PointFun K)(idx:Nat→Nat)(c:K)
 (h:∀n,u n 0 (1/2)≤c)(hU:UniformMap (fun n=>u (idx n)) v):v 0 (1/2)≤c:=by
 by_cases hp:v 0 (1/2)≤c
 · exact hp
 · obtain ⟨N,hN⟩:=hU (v 0 (1/2)-c) (by grind)
   have h0:=hN N (by omega) 0 (1/2) (by unfold sqClosed;grind)
   have h1:=h (idx N)
   dsimp at h0
   unfold absK at h0
   split at h0 <;> grind
theorem lower_survives (u:Nat→PointFun K)(v:PointFun K)(idx:Nat→Nat)(c:K)
 (h:∀n,c≤u n 0 (1/2))(hU:UniformMap (fun n=>u (idx n)) v):c≤v 0 (1/2):=by
 by_cases hp:c≤v 0 (1/2)
 · exact hp
 · obtain ⟨N,hN⟩:=hU (c-v 0 (1/2)) (by grind)
   have h0:=hN N (by omega) 0 (1/2) (by unfold sqClosed;grind)
   have h1:=h (idx N)
   dsimp at h0
   unfold absK at h0
   split at h0 <;> grind
def RectCompare (rho:K→K)(u:PointFun K):Prop:=
 ∀v:PointFun K,ContOn v rectClosed→ActualSubsol v (fun _ y=>rho y) rectOpen→
 (∀x y,rectClosed x y→¬rectOpen x y→v x y≤u x y)→
 ∀x y,rectOpen x y→v x y≤u x y
theorem slow_actual (P:Params K)(sup:SupSeq K)
 (hMass:∀k,P.a k*P.a k*P.ell k=4*P.eta k*P.eta k*P.w k)
 (δ W η0 R:K)(hδ:0<δ)(hW:0<W)(hR:0<R)(hWR:W*R=4)
 (hScale:W*W*W*η0*η0=64)(G:GeometricFront K W η0)(u:PointFun K)
 (hLocal:∀x y,rectOpen x y→smoothCase P sup hMass δ W G.tau x y∨kinkCase G.tau x y)
 (hCont:ContOn (fun x y=>posPart (G.tau x y)) rectClosed)
 (hNonneg:∀x y,rectClosed x y→0≤u x y)
 (hBase:∀x,-1/2≤x→x≤1/2→R/8≤u x 0)
 (hCompare:RectCompare (fun y=>Theta P sup y+δ) u):R/16≤u 0 (1/2):=by
 have hSub:=line_subsol_implies_actual _ _ _ (finite_front_subsol P sup hMass δ W (by grind) hW G.tau hLocal)
 have hBd:=front_boundary G R hW hR hWR hScale u hNonneg hBase
 have hComp:=hCompare (fun x y=>posPart (G.tau x y)) hCont hSub hBd 0 (1/2) (by unfold rectOpen;grind)
 have he:=G.inverse 0 (1/2) (by grind) (by grind)
 rw[G.center] at he
 have hT:G.tau 0 (1/2)=R/16:=by
   by_cases h:G.tau 0 (1/2)=R/16
   · exact h
   · have h1:2*W*(G.tau 0 (1/2))=1/2:=by grind
     have h2:2*W*(R/16)=1/2:=by grind
     grind
 rw[hT,posPart_pos _ (by grind)] at hComp
 exact hComp
-- Actual structural interfaces of the real quadrature and the standard compact cap.
structure FastGeometry (u:PointFun K)(root:K→K):Type where
 cap:K→K
 spec:CapSpec cap u
 mono:∀x y,x≤y→cap y≤cap x
 cont:LeftContinuity cap
 top:cap 1=0
 max:CompactMaxInterface u root
def SlowRealization (P:Params K)(sup:SupSeq K)
 (hMass:∀k,P.a k*P.a k*P.ell k=4*P.eta k*P.eta k*P.w k)(δ W η0:K):Prop:=
 ∃G:GeometricFront K W η0,
 ContOn (fun x y=>posPart (G.tau x y)) rectClosed∧
 ∀x y,rectOpen x y→smoothCase P sup hMass δ W G.tau x y∨kinkCase G.tau x y
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem shifted_continuous (rho:K→K)(hC:ContDensity rho)(d:K):
 ContDensity (fun y=>rho y+d):=by
 intro y e he
 obtain ⟨r,hr,h⟩:=hC y e he
 refine ⟨r,hr,?_⟩
 intro z hz
 have hEq:rho z+d-(rho y+d)=rho z-rho y:=by grind
 rw[hEq]
 exact h z hz

theorem two_distinct_layered_solutions (P:Params K)(sup:SupSeq K)(reg:PointFun K→Prop)
 (A:AnalyticData reg)(r B δ:Nat→K)(rt:K→K)(hr:CubeRootData rt)
 (hTaylor:ActualTaylorInterface rt)(hGeo:GeoDecay r)
 (R η0 W:K)(hR:0<R)(hη0:0<η0)(hW:0<W)(hRroot:cube R=η0*η0)
 (hWR:W*R=4)(hScale:W*W*W*η0*η0=64)
 (hMass:∀k,P.a k*P.a k*P.ell k=4*P.eta k*P.eta k*P.w k)
 (hB:∀k,0≤B k)(hRoot:∀k,cube (B k)=P.a k*P.a k*P.ell k*P.ell k)
 (hCount:∀k,(P.n k:K)*P.eta k*P.eta k*P.eta k*P.eta k≤
   cube ((qBudget k:K)/8)*η0*η0*P.a k*P.a k)
 (hADecay:∀e:K,0<e→∃N:Nat,∀k≥N,P.a k<e)
 (hδ:∀n,0<δ n∧δ n≤1)
 (hδDecay:∀e:K,0<e→∃N:Nat,∀n≥N,δ n<e)
 (hCont:ContDensity (Theta P sup))
 (hPartialCont:∀n,ContDensity (fun y=>partialTheta P y n))
 (hFastGeo:∀f u, Solution f u→Nonempty (FastGeometry u rt))
 (hSlow:∀n,SlowRealization P sup hMass (δ n) W η0)
 (hBase:∀n u,Solution (fun y=>Theta P sup y+δ n) u→
   ∀x,-1/2≤x→x≤1/2→R/8≤u x 0)
 (hCompare:∀n u,Solution (fun y=>Theta P sup y+δ n) u→RectCompare (fun y=>Theta P sup y+δ n) u):
 ∃u v,Solution (Theta P sup) u∧Solution (Theta P sup) v∧u 0 (1/2)≤R/32∧R/16≤v 0 (1/2)∧u≠v:=by
 classical
 let f:Nat→K→K:=fun n y=>partialTheta P y n
 have hs:∀n,∃u,reg u∧Solution (f n) u:=fun n=>
   nonnegative_solve reg A (f n) δ (hPartialCont n) (fun y=>partialTheta_bounds P y n) hδ hδDecay
 let u:Nat→PointFun K:=fun n=>Classical.choose (hs n)
 have hu:∀n,reg (u n)∧Solution (f n) (u n):=fun n=>Classical.choose_spec (hs n)
 have hUpper:∀n,u n 0 (1/2)≤R/32:=by
   intro n
   let S:Solution (f n) (u n):=(hu n).2
   obtain ⟨G⟩:=hFastGeo (f n) (u n) S
   have hLaw:=full_fast_law_actual (u n) (f n) G.cap rt hr hTaylor G.max S.sub S.bd
     (fun y=>partialTheta_bounds P y n) G.spec
   have hFast:=finite_fast_upper P sup B hB R η0 (by grind) (by grind) hRroot hMass hRoot hCount
     n G.cap G.mono G.cont hLaw r hGeo G.top
   have hPt:=G.spec.2.1 (1/2) 0 (1/2) (by unfold sqClosed;grind) (by grind)
   exact Std.le_trans hPt hFast
 have hf:UniformDensity f (Theta P sup):=by
   intro e he
   obtain ⟨N,hN⟩:=uniform_truncation P sup hADecay e he
   refine ⟨N,?_⟩
   intro n hn y
   have h1:=hN n hn y
   dsimp[f]
   unfold absK at *
   split at h1 <;> split <;> grind
 obtain ⟨U,idx,hIdx,hLim,hReg,hU⟩:=A.limit f u (Theta P sup) hu hf
 have hUM:=upper_survives u U idx (R/32) hUpper hLim
 let g:Nat→K→K:=fun n y=>Theta P sup y+δ n
 have hp:∀n,∃v,reg v∧Solution (g n) v:=by
   intro n
   apply A.positive
   · exact shifted_continuous (Theta P sup) hCont (δ n)
   · intro y
     have h1:=Theta_bounds P sup y
     have h2:=hδ n
     dsimp[g]
     grind
 let v:Nat→PointFun K:=fun n=>Classical.choose (hp n)
 have hv:∀n,reg (v n)∧Solution (g n) (v n):=fun n=>Classical.choose_spec (hp n)
 have hLower:∀n,R/16≤v n 0 (1/2):=by
   intro n
   obtain ⟨G,hC,hL⟩:=hSlow n
   apply slow_actual P sup hMass (δ n) W η0 R (hδ n).1 hW hR hWR hScale G (v n) hL hC
   · intro x y hxy
     apply (hv n).2.nonneg
     unfold rectClosed at hxy
     unfold sqClosed
     grind
   · exact hBase n (v n) (hv n).2
   · exact hCompare n (v n) (hv n).2
 have hg:UniformDensity g (Theta P sup):=by
   intro e he
   obtain ⟨N,hN⟩:=hδDecay e he
   refine ⟨N,?_⟩
   intro n hn y
   have h0:0≤δ n:=by have:=hδ n;grind
   have hEq:g n y-Theta P sup y=δ n:=by dsimp[g];grind
   rw[hEq,absK,if_pos h0]
   exact hN n hn
 obtain ⟨V,jdx,hJdx,hLimV,hRegV,hV⟩:=A.limit g v (Theta P sup) hv hg
 have hVM:=lower_survives v V jdx (R/16) hLower hLimV
 refine ⟨U,V,hU,hV,hUM,hVM,?_⟩
 intro hEq
 rw[hEq] at hUM
 grind
end PeelingNonuniqueness
#print axioms PeelingNonuniqueness.nonnegative_solve
#print axioms PeelingNonuniqueness.slow_actual
#print axioms PeelingNonuniqueness.two_distinct_layered_solutions

