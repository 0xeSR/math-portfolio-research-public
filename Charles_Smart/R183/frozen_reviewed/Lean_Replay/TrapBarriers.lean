import LinearTraps
namespace TrapBarriers
open Lean.Grind LinearTraps
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
structure IntegralData (K:Type) [Field K] [LE K] where
 I:(K→K)→K→K→K
 OK:(K→K)→K→K→Prop
 restrict:∀f a b c d,OK f a b→a≤c→c≤d→d≤b→OK f c d
 constant:∀c a b,a≤b→OK (fun _=>c) a b
 const:∀c a b,a≤b→I (fun _=>c) a b=c*(b-a)
 addInterval:∀f a b c, a≤b→b≤c→OK f a c→I f a c=I f a b+I f b c
 mono:∀f g a b,a≤b→OK f a b→OK g a b→(∀x,a≤x→x≤b→f x≤g x)→I f a b≤I g a b
noncomputable def trapW (J:IntegralData K)(E:PowerData K)(d b q R r:K):K:=J.I (shape E q) r R/(d*b)
theorem trap_height (J:IntegralData K)(E:PowerData K)(d b q R r:K)
 (hd:0<d)(hb:0<b)(hq:0≤q)(hR:4≤R)(hr:0≤r)(hr2:r≤R/2)
 (hOK:J.OK (shape E q) r R):
 R*E.pow R (-q)/(2*d*b)≤trapW J E d b q R r:=by
 have hRpos:0<R:=by grind
 have hP:0<E.pow R (-q):=by rw[E.powExp _ _ hRpos];exact E.expPos _
 have h1:J.OK (shape E q) r (R/2):=J.restrict _ _ _ _ _ hOK (by grind) hr2 (by grind)
 have h2:J.OK (shape E q) (R/2) R:=J.restrict _ _ _ _ _ hOK hr2 (by grind) (by grind)
 have hNon:0≤J.I (shape E q) r (R/2):=by
   have hh:=J.mono (fun _=>(0:K)) (shape E q) r (R/2) hr2 (J.constant _ _ _ hr2) h1 (by
     intro x hx hy
     by_cases h:x=0
     · rw[h];unfold shape;rw[if_pos (by grind)];grind
     · exact (show 0≤shape E q x by have:=shape_bounds E q x hq (by grind);grind))
   rw[J.const _ _ _ hr2] at hh
   grind
 have hL:J.I (fun _=>E.pow R (-q)) (R/2) R≤J.I (shape E q) (R/2) R:=by
   apply J.mono _ _ _ _ (by grind) (J.constant _ _ _ (by grind)) h2
   intro x hx hy
   have hDec:=E.powDec (-q) x R (by grind) (by grind) hy
   exact Std.le_trans hDec ((shape_bounds E q x hq (by grind)).2.2 (by grind))
 rw[J.const _ _ _ (by grind)] at hL
 have hAdd:=J.addInterval (shape E q) r (R/2) R hr2 (by grind) hOK
 have hN:R*E.pow R (-q)/2≤J.I (shape E q) r R:=by grind
 have hDen:0<d*b:=OrderedRing.mul_pos hd hb
 have hi:0≤(d*b)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hm:=OrderedRing.mul_le_mul_of_nonneg_right hN hi
 have hEq:(2*d*b)⁻¹=(2:K)⁻¹*(d*b)⁻¹:=by
   have h1:(2*d*b)*(2*d*b)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have h2:(d*b)*(d*b)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have h3:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind
 unfold trapW
 rw[Field.div_eq_mul_inv, Field.div_eq_mul_inv,hEq]
 have hE:R*E.pow R (-q) / 2 * (d*b)⁻¹=R*E.pow R (-q)*((2:K)⁻¹*(d*b)⁻¹):=by grind
 rw[←hE]
 exact hm
theorem annulus_hessian_nonneg (n:Nat)(A:Nat→Nat→K)(e:Nat→K)(D c d β:K)
 (hD:0<D)(hc:0<c)(hTr:trace n A≤d)
 (hβ:0<β)(hDβ:d≤D*β)
 (hType:rad n A e=1∨β≤rad n A e)(hβ1:β≤1):
 0≤contract n A (proj e (-c) (c*(D+2))):=by
 rw[contraction]
 have hRad:β≤rad n A e:=by rcases hType with h|h <;> grind
 have hh:=OrderedRing.mul_le_mul_of_nonneg_left hRad (show 0≤D by grind)
 have hPlus:=OrderedRing.mul_nonneg (show 0≤(2:K) by grind) (show 0≤rad n A e by grind)
 have hP:(0:K)≤(D+2)*rad n A e-trace n A:=by grind
 have hM:=OrderedRing.mul_nonneg (show 0≤c by grind) hP
 grind
structure RadialPower (K:Type)[Field K][LE K][LT K] extends PowerData K where
 pos:∀r a,0<r→0<pow r a
 strictDec:∀a x y,a<0→0<x→x<y→pow y a<pow x a
 mul:∀r s a,0<r→0<s→pow (r*s) a=pow r a*pow s a
 div:∀r s a,0<r→0<s→pow (r/s) a=pow r a/pow s a
 neg:∀r a,0<r→pow r (-a)=(pow r a)⁻¹
 two:∀a,1≤a→2≤pow 2 a
def annulusZ (E:RadialPower K)(M R L D r:K):K:=
 M*(E.pow r (-D)-E.pow L (-D))/(E.pow (R/2) (-D)-E.pow L (-D))
theorem annulus_boundary (E:RadialPower K)(M R L D:K)(hR:0<R)(hL:R/2<L)(hD:0<D):
 annulusZ E M R L D (R/2)=M∧annulusZ E M R L D L=0:=by
 have hP:=E.strictDec (-D) (R/2) L (by grind) (by grind) hL
 have h0:E.pow (R/2) (-D)-E.pow L (-D)≠0:=by grind
 have hC:(E.pow (R/2) (-D)-E.pow L (-D))*(E.pow (R/2) (-D)-E.pow L (-D))⁻¹=1:=Field.mul_inv_cancel h0
 unfold annulusZ
 grind
theorem annulus_transfer (E:RadialPower K)(M R L D r:K)(hM:0≤M)(hR:0<R)
 (hLR:R<L)(hRr:R/2≤r)(hr:r≤L/2)(hD:1≤D):
 (M/2)*E.pow (R/L) D≤annulusZ E M R L D r:=by
 let f:=fun x=>E.pow x (-D)
 have hL:0<L:=by grind
 have hR2:0<R/2:=by grind
 have hL2:0<L/2:=by grind
 have hr0:0<r:=by grind
 have hd:0<D:=by grind
 have hDen:0<f (R/2)-f L:=E.strictDec (-D) _ _ (by grind) hR2 (by grind) |> fun h=>by
   change E.pow L (-D)<E.pow (R/2) (-D) at h
   dsimp[f];grind
 have hF:0<f (R/2):=E.pos _ _ hR2
 have hFL:0<f L:=E.pos _ _ hL
 have hFL2:0<f (L/2):=E.pos _ _ hL2
 have hD2:0<E.pow 2 D:=E.pos _ _ (by grind)
 have h2:=E.two D hD
 have ht:f (L/2)=f L*E.pow 2 D:=by
   dsimp[f]
   rw[E.div _ _ _ hL (by grind),E.neg 2 D (by grind)]
   have hInv:(E.pow 2 D)*(E.pow 2 D)⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind
 have hf2:=OrderedRing.mul_le_mul_of_nonneg_left h2 (show 0≤f L by grind)
 have hN:(f (L/2))/2≤f r-f L:=by
   have hDec:=E.powDec (-D) r (L/2) (by grind) hr0 hr
   change f (L/2)≤f r at hDec
   grind
 have hDinv:0≤(f (R/2)-f L)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hDi:0≤(f (R/2))⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hDcan:(f (R/2)-f L)*(f (R/2)-f L)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hDcan2:f (R/2)*(f (R/2))⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hInv:(f (R/2))⁻¹≤(f (R/2)-f L)⁻¹:=by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show f (R/2)-f L≤f (R/2) by grind) hDinv
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left h1 hDi
   have hA:(f (R/2))⁻¹*((f (R/2)-f L)*(f (R/2)-f L)⁻¹)=(f (R/2))⁻¹:=by rw[hDcan];grind
   have hB:(f (R/2))⁻¹*(f (R/2)*(f (R/2)-f L)⁻¹)=(f (R/2)-f L)⁻¹:=by grind
   rw[hA,hB] at h3
   exact h3
 have hRatio:f (L/2)/f (R/2)=E.pow (R/L) D:=by
   have hRL:(L/2)/(R/2)=L/R:=by
     have h1:R*R⁻¹=1:=Field.mul_inv_cancel (by grind)
     have h2:R/2*(R/2)⁻¹=1:=Field.mul_inv_cancel (by grind)
     grind
   have h1:=E.div (L/2) (R/2) (-D) hL2 hR2
   rw[hRL,E.div L R (-D) hL hR,E.neg L D hL,E.neg R D hR] at h1
   dsimp[f]
   rw[←E.div (L/2) (R/2) (-D) hL2 hR2,hRL,E.div L R (-D) hL hR,E.neg L D hL,E.neg R D hR,E.div R L D hR hL]
   have hPL:=E.pos L D hL
   have hPR:=E.pos R D hR
   have hcL:E.pow L D*(E.pow L D)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have hcR:E.pow R D*(E.pow R D)⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hN hDinv
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hInv (show 0≤f (L/2)/2 by exact div_nonneg _ _ (by grind) (by grind))
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans h2 h1) hM
 change (M/2)*E.pow (R/L) D≤M*(f r-f L)/(f (R/2)-f L)
 rw[←hRatio]
 have hA:(M/2)*(f (L/2)/f (R/2))=M*(f (L/2)/2*(f (R/2))⁻¹):=by grind
 have hB:M*(f r-f L)/(f (R/2)-f L)=M*((f r-f L)*(f (R/2)-f L)⁻¹):=by grind
 rw[hA,hB]
 exact h3
end TrapBarriers
#print axioms TrapBarriers.trap_height
#print axioms TrapBarriers.annulus_hessian_nonneg
#print axioms TrapBarriers.annulus_boundary
#print axioms TrapBarriers.annulus_transfer

