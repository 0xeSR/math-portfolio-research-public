import PeelingFastBarrier
import PeelingBump
namespace PeelingSlowFront
open Lean.Grind SmartPeeling LayeredPeeling PeelingFastBarrier PeelingBump
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def rectClosed (x y:K):Prop:= -1/2≤x∧x≤1/2∧0≤y∧y≤1
def rectOpen (x y:K):Prop:= -1/2<x∧x<1/2∧0<y∧y<1
def smoothCase (P:Params K)(sup:SupSeq K)
 (hMass:∀k,P.a k*P.a k*P.ell k=4*P.eta k*P.eta k*P.w k)
 (δ W:K)(tau:PointFun K)(x y:K):Prop:=
 ∃n:Nat,∃r:Nat→K,∃j:FrontJet K,
 (∀i,r i≤debt i)∧(-j.gt=2*W*productFactor r n)∧0≤j.d∧
 j.gxx= -(W*W*W*j.d*j.d)∧
 (j.d=δ∨∃k:Nat,∃i:Fin (P.n k),j.d*j.d=profile (chosenBump P sup hMass k i) y)∧
 LineTaylor tau x y j.px j.py j.xx j.xy j.yy
def kinkCase (tau:PointFun K)(x y:K):Prop:=
 ∃l r a b v:K,0<v∧a<b∧l= -b/v∧r= -a/v∧OneSided (fun x=>tau x y) x l r

theorem exact_front_cover (P:Params K)(sup:SupSeq K)
 (hMass:∀k,P.a k*P.a k*P.ell k=4*P.eta k*P.eta k*P.w k)
 (δ W:K)(hδ:0≤δ)(tau:PointFun K)
 (hLocal:∀x y,rectOpen x y→smoothCase P sup hMass δ W tau x y∨kinkCase tau x y):
 FrontCover tau (fun _ y=>Theta P sup y+δ) rectOpen W:=by
 intro x y hRect
 rcases hLocal x y hRect with ⟨n,r,j,hR,hV,hd,hcurv,hD,hT⟩|⟨l,r,a,b,v,hv,hab,hl,hr,hSide⟩
 · left
   have hTheta:=Theta_bounds P sup y
   have hle:j.d≤Theta P sup y+δ:=by
     rcases hD with hEq|⟨k,i,hE⟩
     · rw[hEq];grind
     · have hP:=(chosenBump_spec P sup hMass k i).2.2.2 y
       rw[←hE] at hP
       by_cases he:j.d≤Theta P sup y
       · grind
       · have hp:0<j.d:=by grind
         have h1:=OrderedRing.mul_lt_mul_of_pos_right (show Theta P sup y<j.d by grind) hp
         have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show Theta P sup y≤j.d by grind) hTheta.1
         grind
   exact ⟨n,r,j,hR,hV,⟨hd,hle,hcurv⟩,hT⟩
 · right
   have hi:0<v⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hv
   have hp:=OrderedRing.mul_lt_mul_of_pos_right hab hi
   exact ⟨l,r,by grind,hSide⟩

theorem finite_front_subsol (P:Params K)(sup:SupSeq K)
 (hMass:∀k,P.a k*P.a k*P.ell k=4*P.eta k*P.eta k*P.w k)
 (δ W:K)(hδ:0≤δ)(hW:0<W)(tau:PointFun K)
 (hLocal:∀x y,rectOpen x y→smoothCase P sup hMass δ W tau x y∨kinkCase tau x y):
 Subsol (fun x y=>posPart (tau x y)) (fun _ y=>Theta P sup y+δ) rectOpen:=
 full_clipped_front tau _ rectOpen W hW (exact_front_cover P sup hMass δ W hδ tau hLocal)

structure GeometricFront (K:Type) [Field K] [LE K] [LT K] (W η0:K) where
 g:PointFun K
 tau:PointFun K
 inverse:∀x y,-1/2≤x→x≤1/2→g x (tau x y)=y
 decreasing:∀x t t',-1/2≤x→x≤1/2→t<t'→g x t'<g x t
 center:∀t,g 0 t=1-2*W*t
 even:∀x t,g (-x) t=g x t
 medial:∀x t,-1/2≤x→x≤1/2→g x t≤g 0 t
 side:∀t,g (1/2) t≤g (1/4) t-W*W*W*η0*η0/64

theorem front_tau_le (G:GeometricFront K W η0)(x y t:K)
 (hx:-1/2≤x)(hx2:x≤1/2)(h:G.g x t≤y):G.tau x y≤t:=by
 by_cases he:G.tau x y≤t
 · exact he
 · have h1:=G.decreasing x t (G.tau x y) hx hx2 (by grind)
   rw[G.inverse x y hx hx2] at h1
   grind
theorem front_boundary (G:GeometricFront K W η0)(R:K)(_hW:0<W)(_hR:0<R)(hWR:W*R=4)
 (hScale:W*W*W*η0*η0=64)(u:PointFun K)
 (hNonneg:∀x y,rectClosed x y→0≤u x y)
 (hBase:∀x,-1/2≤x→x≤1/2→R/8≤u x 0):
 ∀x y,rectClosed x y→¬rectOpen x y→posPart (G.tau x y)≤u x y:=by
 intro x y hC hO
 have hx:=hC.1
 have hx2:=hC.2.1
 have hy:=hC.2.2.1
 have hy2:=hC.2.2.2
 by_cases h:y=0
 · subst y
   have h1:=G.medial x (R/8) hx hx2
   rw[G.center] at h1
   have h2:G.g x (R/8)≤0:=by grind
   have hT:=front_tau_le G x 0 (R/8) hx hx2 h2
   apply posPart_le
   · exact hNonneg x 0 hC
   · have hh:=hBase x hx hx2;grind
 · have hPos:0<y:=by grind
   have hCases:y=1∨x=1/2∨x= -1/2:=by unfold rectOpen at hO;grind
   have hG:G.g x 0≤y:=by
     rcases hCases with hY|hX|hX
     · have h1:=G.medial x 0 hx hx2
       rw[G.center] at h1;grind
     · rw[hX]
       have h1:=G.side 0
       have h2:=G.medial (1/4) 0 (by grind) (by grind)
       rw[G.center] at h2
       rw[hScale] at h1
       grind
     · have hEq:x= -(1/2:K):=by grind
       rw[hEq,G.even]
       have h1:=G.side 0
       have h2:=G.medial (1/4) 0 (by grind) (by grind)
       rw[G.center] at h2
       rw[hScale] at h1
       grind
   have hT:=front_tau_le G x y 0 hx hx2 hG
   rw[PeelingFastBarrier.pospart_zero _ hT]
   exact hNonneg x y hC

def PositiveRectComparison (rho:PointFun K)(u:PointFun K):Prop:=
 ∀v:PointFun K,Subsol v rho rectOpen→
 (∀x y,rectClosed x y→¬rectOpen x y→v x y≤u x y)→
 ∀x y,rectOpen x y→v x y≤u x y

theorem finite_slow_lower (P:Params K)(sup:SupSeq K)
 (hMass:∀k,P.a k*P.a k*P.ell k=4*P.eta k*P.eta k*P.w k)
 (δ W η0 R:K)(hδ:0<δ)(hW:0<W)(hR:0<R)(hWR:W*R=4)
 (hScale:W*W*W*η0*η0=64)(G:GeometricFront K W η0)(u:PointFun K)
 (hLocal:∀x y,rectOpen x y→smoothCase P sup hMass δ W G.tau x y∨kinkCase G.tau x y)
 (hNonneg:∀x y,rectClosed x y→0≤u x y)
 (hBase:∀x,-1/2≤x→x≤1/2→R/8≤u x 0)
 (hCompare:PositiveRectComparison (fun _ y=>Theta P sup y+δ) u):
 R/16≤u 0 (1/2):=by
 have hSub:=finite_front_subsol P sup hMass δ W (by grind) hW G.tau hLocal
 have hBd:=front_boundary G R hW hR hWR hScale u hNonneg hBase
 have hComp:=hCompare (fun x y=>posPart (G.tau x y)) hSub hBd 0 (1/2) (by unfold rectOpen;grind)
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
end PeelingSlowFront

#print axioms PeelingSlowFront.exact_front_cover
#print axioms PeelingSlowFront.finite_front_subsol
#print axioms PeelingSlowFront.front_boundary
#print axioms PeelingSlowFront.finite_slow_lower

