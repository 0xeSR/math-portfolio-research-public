import PeelingNonuniqueness
namespace PeelingHolderPrincipal
open Lean.Grind SmartPeeling LayeredPeeling PeelingFastBarrier PeelingChargeBudget PeelingActualTests PeelingSlowFront PeelingNonuniqueness
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
def Holder (f pow:K→K)(C:K):Prop:=∀x y,absK (f x-f y)≤C*pow (absK (x-y))
theorem holder_abs (f pow:K→K)(C:K)(h:∀x y,f x-f y≤C*pow (absK (x-y))):Holder f pow C:=by
 intro x y
 have h1:=h x y
 have h2:=h y x
 have hA:absK (x-y)=absK (y-x):=by unfold absK;split <;> split <;> grind
 rw[←hA] at h2
 rw[abs_le_iff]
 exact ⟨by grind,h1⟩
theorem holder_cont (f pow:K→K)(C:K)(h:Holder f pow C)
 (hSmall:∀e:K,0<e→∃r:K,0<r∧∀a,0≤a→a<r→C*pow a<e):ContDensity f:=by
 intro y e he
 obtain ⟨r,hr,hR⟩:=hSmall e he
 refine ⟨r,hr,?_⟩
 intro z hz
 have h1:=h z y
 have h2:=hR (absK (z-y)) (abs_nonneg _) hz
 exact Std.lt_of_le_of_lt h1 h2
theorem complete_holder_principal (P:Params K)(sup:SupSeq K)(reg:PointFun K→Prop)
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
 (pow:K→K)(hPower:PowerData pow)(C:K)(hBasePow:pow 8≤C)
 (hStagePow:∀k,P.a k*pow (4/P.ell k)≤C)
 (hSmall:∀e:K,0<e→∃r:K,0<r∧∀a,0≤a→a<r→C*pow a<e)
 (hFastGeo:∀f u, Solution f u→Nonempty (FastGeometry u rt))
 (hSlow:∀n,SlowRealization P sup hMass (δ n) W η0)
 (hBase:∀n u,Solution (fun y=>Theta P sup y+δ n) u→
   ∀x,-1/2≤x→x≤1/2→R/8≤u x 0)
 (hCompare:∀n u,Solution (fun y=>Theta P sup y+δ n) u→RectCompare (fun y=>Theta P sup y+δ n) u):
 Holder (Theta P sup) pow C∧(∀y,0≤Theta P sup y∧Theta P sup y≤1)∧
 ∃u v,Solution (Theta P sup) u∧Solution (Theta P sup) v∧u 0 (1/2)≤R/32∧R/16≤v 0 (1/2)∧u≠v:=by
 have hH:Holder (Theta P sup) pow C:=holder_abs _ _ _ (density_holder P sup pow hPower C hBasePow hStagePow)
 have hP:∀n,Holder (fun y=>partialTheta P y n) pow C:=fun n=>
   holder_abs _ _ _ (fun x y=>partial_holder P pow hPower C hBasePow hStagePow x y n)
 refine ⟨hH,Theta_bounds P sup,?_⟩
 apply two_distinct_layered_solutions P sup reg A r B δ rt hr hTaylor hGeo R η0 W hR hη0 hW hRroot hWR hScale hMass hB hRoot hCount hADecay hδ hδDecay
   (holder_cont _ _ _ hH hSmall) (fun n=>holder_cont _ _ _ (hP n) hSmall)
   hFastGeo hSlow hBase hCompare
end PeelingHolderPrincipal
#print axioms PeelingHolderPrincipal.complete_holder_principal

