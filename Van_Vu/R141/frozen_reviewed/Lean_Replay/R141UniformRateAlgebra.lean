
import R141DyadicNormBudgets
import R141ActualHullNormal
namespace R141UniformRateAlgebra
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141PositiveRoots R141RationalMoments R141DyadicNormBudgets R141MarkedEmptiness R141MarkedOccupancy R141L2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem pPow_one (sup:SupExists (K:=K))(d:Nat):pPow sup d (1:K)=1:=by
 unfold pPow
 rw[root_eq sup _ (denom_pos d) 1 1 (by grind) (power_one _)]
 grind
theorem pPow_inv (sup:SupExists (K:=K))(d:Nat)(x:K)(hx:0<x):
 pPow sup d x⁻¹=(pPow sup d x)⁻¹:=by
 have h:=pPow_mul sup d x x⁻¹ (Std.le_of_lt hx) (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hx))
 have hX:x*x⁻¹=1:=Field.mul_inv_cancel (by grind)
 rw[hX,pPow_one] at h
 have hP:=pPow_positive sup d x hx
 grind
theorem exponent_decay_both (sup:SupExists (K:=K))(d:Nat)(V:K)(hV:1≤V):
 let q:=denom d
 let r:=posRoot sup 2 V
 let p:=pRoot sup d V
 let z:=posRoot sup (2*(2*q+1)) V
 0<z∧p*r⁻¹=z⁻¹∧V*(pPow sup d r)⁻¹≤z⁻¹:=by
 dsimp
 let q:=denom d
 let r:=posRoot sup 2 V
 let p:=pRoot sup d V
 let z:=posRoot sup (2*(2*q+1)) V
 have hq:0<q:=denom_pos d
 have hz:0<z:=(root_spec sup _ (by omega) V (by grind)).1
 have hzPow:power z (2*(2*q+1))=V:=(root_spec sup _ (by omega) V (by grind)).2
 have hz1:1≤z:=by
   have h:=root_mono sup (2*(2*q+1)) (by omega) 1 V (by grind) hV
   have he:posRoot sup (2*(2*q+1)) (1:K)=1:=root_eq sup _ (by omega) 1 1 (by grind) (power_one _)
   rw[he] at h;exact h
 have hrEq:r=power z (2*q+1):=by
   unfold r
   apply root_eq sup 2 (by omega) V _ (R141PoissonAnalytic.power_positive _ hz _)
   rw[power_iterate]
   have he:(2*q+1)*2=2*(2*q+1):=by omega
   rwa[he]
 have hRoot2:posRoot sup (2*q+1) V=power z 2:=by
   apply root_eq sup _ (by omega) V _ (R141PoissonAnalytic.power_positive _ hz _)
   rw[power_iterate];exact hzPow
 have hpEq:p=power z (2*q):=by
   unfold p pRoot
   change power (posRoot sup (2*q+1) V) q=_
   rw[hRoot2,power_iterate]
 have hr:0<r:=by rw[hrEq];exact R141PoissonAnalytic.power_positive _ hz _
 have hp:0<p:=by rw[hpEq];exact R141PoissonAnalytic.power_positive _ hz _
 have hRatio:p*r⁻¹=z⁻¹:=by
   have h:r=z*p:=by rw[hrEq,hpEq,show 2*q+1=1+2*q by omega,power_add];simp only[power];grind
   have h1:=Field.mul_inv_cancel (show r≠0 by grind)
   have h2:=Field.mul_inv_cancel (show z≠0 by grind)
   grind
 have hrSq:r*r=V:=by
   have h:power r 2=V:=(root_spec sup 2 (by omega) V (by grind)).2
   simp only[power] at h
   grind
 have hZq:power z q≤r:=by
   rw[hrEq]
   have he:2*q+1=q+(q+1):=by omega
   rw[he,power_add]
   have h:=R141PoissonSeries.power_monotone (1:K) z (by grind) hz1 (q+1)
   rw[power_one] at h
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt (R141PoissonAnalytic.power_positive _ hz q))
   grind
 have hRootQ:z≤posRoot sup q r:=by
   have h:=root_mono sup q hq (power z q) r (R141PoissonAnalytic.power_positive _ hz _) hZq
   rw[root_eq sup q hq _ z hz rfl] at h;exact h
 have hh:0<posRoot sup q r:=(root_spec sup q hq r hr).1
 have hP:pPow sup d r=V*posRoot sup q r:=by unfold pPow;rw[hrSq]
 have hI:V*(pPow sup d r)⁻¹=(posRoot sup q r)⁻¹:=by
   have h1:=Field.mul_inv_cancel (show V≠0 by grind)
   have h2:=Field.mul_inv_cancel (show posRoot sup q r≠0 by grind)
   have h3:=Field.mul_inv_cancel (show pPow sup d r≠0 by have h:=pPow_positive sup d r hr;grind)
   grind
 exact ⟨hz,hRatio,by rw[hI];exact inverse_order z (posRoot sup q r) hz hRootQ⟩
end R141UniformRateAlgebra
#print axioms R141UniformRateAlgebra.exponent_decay_both

namespace R141UniformRateAlgebra
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141PositiveRoots R141RationalMoments R141DyadicNormBudgets R141MarkedOccupancy R141L2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem poisson_uniform_rate_algebra (sup:SupExists (K:=K))(d:Nat)(t lam V α C1 C2 s0 Sraw Ap:K)
 (ht:0<t)(hLam:0≤lam)(hLT:lam*t=1)(hV:1≤V)(hα:0<α)(_hC1:0≤C1)(hC2:0≤C2)(hs0:0<s0)(hS:0≤Sraw)(hAp:0≤Ap)
 (hSigma:α*t*posRoot sup 2 V≤s0)
 (hSraw:Sraw≤C1*t*t*t*posRoot sup 2 V*pRoot sup d V)
 (hP:Ap≤C2*t*pPow sup d t*V):
 lam*10*(s0⁻¹*s0⁻¹*Sraw+pPow sup d s0⁻¹*Ap)≤
 10*(C1*α⁻¹*α⁻¹+C2*pPow sup d α⁻¹)*(posRoot sup (2*(2*denom d+1)) V)⁻¹:=by
 let r:=posRoot sup 2 V
 let p:=pRoot sup d V
 let z:=posRoot sup (2*(2*denom d+1)) V
 have hr:0<r:=(root_spec sup 2 (by omega) V (by grind)).1
 have hp:0<p:=pRoot_positive sup d V (by grind)
 obtain ⟨hz,hRat,hRat2⟩:=exponent_decay_both sup d V hV
 have hzI:0<z⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hz
 have hR:0<α*t*r:=OrderedRing.mul_pos (OrderedRing.mul_pos hα ht) hr
 have haI:0<α⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hα
 have htI:0<t⁻¹:=Field.IsOrdered.inv_pos_iff.mpr ht
 have hrI:0<r⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hr
 have hsI:0<s0⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hs0
 have hInv:=inverse_order (α*t*r) s0 hR hSigma
 have hAi:α*α⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hTi:t*t⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hRi:r*r⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hAtri:(α*t*r)*(α*t*r)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hEq:(α*t*r)⁻¹=α⁻¹*t⁻¹*r⁻¹:=by grind
 rw[hEq] at hInv
 let I:=α⁻¹*t⁻¹*r⁻¹
 have hI:0<I:=OrderedRing.mul_pos (OrderedRing.mul_pos haI htI) hrI
 have hInvSq:s0⁻¹*s0⁻¹≤I*I:=by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hInv (Std.le_of_lt hsI)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hInv (Std.le_of_lt hI)
   grind
 have hFirst1:=OrderedRing.mul_le_mul_of_nonneg_right hInvSq hS
 have hFirst2:=OrderedRing.mul_le_mul_of_nonneg_left hSraw (sq_nonneg I)
 unfold sq at hFirst2
 have hFirst:=Std.le_trans hFirst1 hFirst2
 have hFirstL:=OrderedRing.mul_le_mul_of_nonneg_left hFirst hLam
 have hFirstEq:lam*(I*I*(C1*t*t*t*r*p))=C1*α⁻¹*α⁻¹*(p*r⁻¹):=by
   unfold I
   grind
 change lam*(s0⁻¹*s0⁻¹*Sraw)≤lam*(I*I*(C1*t*t*t*r*p)) at hFirstL
 rw[hFirstEq,hRat] at hFirstL
 have hPowInv:=pPow_mono sup d s0⁻¹ I (Std.le_of_lt hsI) hInv
 have hPowI:pPow sup d I=pPow sup d α⁻¹*(pPow sup d t)⁻¹*(pPow sup d r)⁻¹:=by
   unfold I
   rw[pPow_mul sup d _ _ (Std.le_of_lt (OrderedRing.mul_pos haI htI)) (Std.le_of_lt hrI),
      pPow_mul sup d _ _ (Std.le_of_lt haI) (Std.le_of_lt htI),pPow_inv sup d t ht,pPow_inv sup d r hr]
 have hSecond1:=OrderedRing.mul_le_mul_of_nonneg_right hPowInv hAp
 have hSecond2:=OrderedRing.mul_le_mul_of_nonneg_left hP (pPow_nonneg sup d I (Std.le_of_lt hI))
 have hSecond:=Std.le_trans hSecond1 hSecond2
 have hSecondL:=OrderedRing.mul_le_mul_of_nonneg_left hSecond hLam
 rw[hPowI] at hSecondL
 have hTP:pPow sup d t≠0:=by have h:=pPow_positive sup d t ht;grind
 have hTPi:=Field.mul_inv_cancel hTP
 have hSecondEq:lam*(pPow sup d α⁻¹*(pPow sup d t)⁻¹*(pPow sup d r)⁻¹*(C2*t*pPow sup d t*V))=
    C2*pPow sup d α⁻¹*(V*(pPow sup d r)⁻¹):=by grind
 rw[hSecondEq] at hSecondL
 have hSecondB:=OrderedRing.mul_le_mul_of_nonneg_left hRat2 (OrderedRing.mul_nonneg hC2 (pPow_nonneg sup d α⁻¹ (Std.le_of_lt haI)))
 have h2:=Std.le_trans hSecondL hSecondB
 have hTotal:lam*(s0⁻¹*s0⁻¹*Sraw)+lam*(pPow sup d s0⁻¹*Ap)≤
    C1*α⁻¹*α⁻¹*z⁻¹+C2*pPow sup d α⁻¹*z⁻¹:=by grind
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left hTotal (show 0≤(10:K) by grind)
 grind
end R141UniformRateAlgebra
#print axioms R141UniformRateAlgebra.poisson_uniform_rate_algebra

namespace R141UniformRateAlgebra
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141PositiveRoots R141RationalMoments R141DyadicNormBudgets R141MarkedOccupancy R141L2 R141ActualHullNormal
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem poisson_uniform_rate_from_integrals (sup:SupExists (K:=K))(d:Nat)(t lam V α C1 C2 s0 Ap row:K)
 (ht:0<t)(hLam:0≤lam)(hLT:lam*t=1)(hV:1≤V)(hα:0<α)(hC1:0≤C1)(hC2:0≤C2)(hs0:0<s0)(hAp:0≤Ap)(hRow0:0≤row)
 (hSigma:(α*t)*(α*t)*V≤s0*s0)
 (hRow:row≤C1*C1*t*t*t*t*t*t*t*V*(pRoot sup d V*pRoot sup d V))
 (hP:Ap≤C2*t*pPow sup d t*V):
 let Sraw:=posRoot sup 2 (18*lam*row)
 lam*10*(s0⁻¹*s0⁻¹*Sraw+pPow sup d s0⁻¹*Ap)≤
 10*(5*C1*α⁻¹*α⁻¹+C2*pPow sup d α⁻¹)*(posRoot sup (2*(2*denom d+1)) V)⁻¹:=by
 dsimp
 let r:=posRoot sup 2 V
 let p:=pRoot sup d V
 have hr:0<r:=(root_spec sup 2 (by omega) V (by grind)).1
 have hr2:r*r=V:=(root_two_square sup V (by grind)).2
 have hp:0<p:=pRoot_positive sup d V (by grind)
 have hA:0≤α*t*r:=Std.le_of_lt (OrderedRing.mul_pos (OrderedRing.mul_pos hα ht) hr)
 have hSig:α*t*r≤s0:=by
   apply nonneg_root_le _ _ hA (by grind)
   have he:(α*t*r)*(α*t*r)=(α*t)*(α*t)*(r*r):=by grind
   rw[he,hr2]
   exact hSigma
 have hRaw:0≤18*lam*row:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hLam) hRow0
 obtain ⟨hS,hS2⟩:=root_two_square sup _ hRaw
 let B:=5*C1*t*t*t*r*p
 have hB:0≤B:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hC1) (by grind)) (by grind)) (by grind)) (by grind)) (by grind)
 have hC0:0≤C1*C1:=OrderedRing.mul_nonneg hC1 hC1
 have hT0:0≤t:=Std.le_of_lt ht
 have h1:=OrderedRing.mul_nonneg hC0 hT0
 have h2:=OrderedRing.mul_nonneg h1 hT0
 have h3:=OrderedRing.mul_nonneg h2 hT0
 have h4:=OrderedRing.mul_nonneg h3 hT0
 have h5:=OrderedRing.mul_nonneg h4 hT0
 have h6:=OrderedRing.mul_nonneg h5 hT0
 have hC:0≤C1*C1*t*t*t*t*t*t*V*(p*p):=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h6 (show 0≤V by grind)) (sq_nonneg p)
 have hBound:posRoot sup 2 (18*lam*row)≤B:=by
   apply nonneg_root_le _ _ hS hB
   rw[hS2]
   have h:=OrderedRing.mul_le_mul_of_nonneg_left hRow (show 0≤18*lam by grind)
   have he:18*lam*(C1*C1*t*t*t*t*t*t*t*V*(p*p))=18*(C1*C1*t*t*t*t*t*t*V*(p*p)):=by grind
   change 18*lam*row≤18*lam*(C1*C1*t*t*t*t*t*t*t*V*(p*p)) at h
   rw[he] at h
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show (18:K)≤25 by grind) hC
   have he:B*B=25*(C1*C1*t*t*t*t*t*t*V*(p*p)):=by unfold B;grind
   rw[he]
   exact Std.le_trans h h1
 exact poisson_uniform_rate_algebra sup d t lam V α (5*C1) C2 s0 _ Ap ht hLam hLT hV hα (by grind) hC2 hs0 hS hAp hSig hBound hP
theorem explicit_rate_threshold (sup:SupExists (K:=K))(d:Nat)(V eps:K)(_hV:1≤V)(heps:0<eps)
 (h:power eps⁻¹ (2*(2*denom d+1))≤V):
 (posRoot sup (2*(2*denom d+1)) V)⁻¹≤eps:=by
 let k:=2*(2*denom d+1)
 have hk:0<k:=by unfold k;omega
 have hI:0<eps⁻¹:=Field.IsOrdered.inv_pos_iff.mpr heps
 have hRoot:=root_mono sup k hk (power eps⁻¹ k) V (R141PoissonAnalytic.power_positive _ hI _) h
 rw[root_eq sup k hk _ eps⁻¹ hI rfl] at hRoot
 have h:=inverse_order eps⁻¹ (posRoot sup k V) hI hRoot
 have he:eps⁻¹⁻¹=eps:=by grind
 rwa[he] at h
end R141UniformRateAlgebra
#print axioms R141UniformRateAlgebra.poisson_uniform_rate_from_integrals
#print axioms R141UniformRateAlgebra.explicit_rate_threshold

