import SmartSubgradient
namespace SmartLiftedTouch
open Lean.Grind SmartFinsler SmartFinslerJet SmartFinslerGeneral SmartSupConvolution SmartCoercivity SmartSubgradient
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast

theorem positive_small (a b:K)(ha:0<a)(hb:0<b):∃s,0<s∧s≤a∧s≤b:=by
 by_cases h:a≤b
 · exact ⟨a,ha,by grind,h⟩
 · exact ⟨b,hb,by grind,by grind⟩

-- Exact one-sided first-order extraction from a quadratic upper contact.
theorem slope_from_quadratic (a b C rho:K)(hR:0<rho)
 (h:∀s,0<s→s≤rho→a*s≤b*s+C*s*s):a≤b:=by
 by_cases hab:a≤b
 · exact hab
 · obtain ⟨M,hM,hBound⟩:=scalar_bound_exists C
   let d:=a-b
   have hd:0<d:=by unfold d;grind
   have hP:0<2*(M+1):=by grind
   have hInv:0<(2*(M+1))⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hP
   let t:=d*(2*(M+1))⁻¹
   have ht:0<t:=OrderedRing.mul_pos hd hInv
   obtain ⟨s,hs,hsR,hst⟩:=positive_small rho t hR ht
   have hh:=h s hs hsR
   have he:(a*s-b*s)=s*(a-b):=by grind
   have hD:s*d≤s*(C*s):=by unfold d;grind
   have hDivide: d≤C*s:=(Field.IsOrdered.mul_le_mul_iff_of_pos_left hs).1 hD
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hBound.2 (show 0≤s by grind)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hst hM
   have h3:=OrderedRing.mul_lt_mul_of_pos_left (show M<2*(M+1) by grind) ht
   have hcan:2*(M+1)*(2*(M+1))⁻¹=1:=Field.mul_inv_cancel (by grind)
   have heq:t*(2*(M+1))=d:=by unfold t;grind
   rw[heq] at h3
   grind

theorem vertical_slope_one (s C rho:K)(hR:0<rho)
 (h:∀t,Bound rho t→t≤s*t+C*t*t):s=1:=by
 have hpos:=slope_from_quadratic 1 s C rho hR (fun t ht ht' =>by
   have hh:=h t (by unfold Bound;grind)
   grind)
 have hneg:=slope_from_quadratic s 1 C rho hR (fun t ht ht'=>by
   have hh:=h (-t) (by unfold Bound;grind)
   grind)
 grind

theorem vertical_curvature_nonnegative (c:K)
 (h:∀eps,0<eps→∃rho,0<rho∧∀t,Bound rho t→0≤(c+eps)*t*t):
 0≤c:=by
 by_cases hc:0≤c
 · exact hc
 · let eps:=(-c)*(2:K)⁻¹
   have hi:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have hep:0<eps:=OrderedRing.mul_pos (by grind) hi
   have hcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have he:2*eps= -c:=by unfold eps;grind
   obtain ⟨rho,hr,hall⟩:=h eps hep
   have hh:=hall rho (by unfold Bound;grind)
   have hr2:0<rho*rho:=OrderedRing.mul_pos hr hr
   have h1: c+eps<0:=by grind
   have h2:=OrderedRing.mul_lt_mul_of_pos_right h1 hr2
   grind
-- The usual directional derivative bound from Lipschitz u, Taylor
-- contact in each direction, and Euclidean norm squared.
theorem horizontal_gradient_bound {n:Nat}(p:V (K:=K) n)(N:V (K:=K) n→K)(B:K)
 (hB:0≤B)(_hN:∀v,0≤N v)(hSym:∀v,N (scale (-1) v)=N v)
 (hEuclid:N p*N p=dot p p)
 (hDirection:∀v,∃rho C,0<rho∧∀s,0<s→s≤rho→
      (-(B*N v))*s≤dot p v*s+C*s*s):
 N p≤B:=by
 obtain ⟨rho,C,hR,hdir⟩:=hDirection (scale (-1) p)
 have h1:=slope_from_quadratic (-(B*N (scale (-1) p))) (dot p (scale (-1) p)) C rho hR hdir
 rw[hSym,dot_scale,←hEuclid] at h1
 by_cases h:N p≤B
 · exact h
 · have hNp:0<N p:=by grind
   have h2:=OrderedRing.mul_lt_mul_of_pos_right (show B<N p by grind) hNp
   grind

-- Exact lifted test, with actual affine restriction and stabilizing eta
-- penalty. Coordinates denote the displacement from the contact point.
def verticalShift {n:Nat}(b:V (K:=K) n)(c eps:K)(h:V (K:=K) n):K:=
 -(dot b h)*(c+eps)⁻¹
def restrictedTest {n:Nat}(Psi:V (K:=K) n→K→K)(x:V (K:=K) n)(t:K)
 (b:V (K:=K) n)(c eps:K)(y:V (K:=K) n):K:=
 let s:=verticalShift b c eps (sub y x)
 Psi y (t+s)-(t+s)+eps*(2:K)⁻¹*(s*s)
theorem restriction_center {n:Nat}(Psi:V (K:=K) n→K→K)(x:V (K:=K) n)(t:K)
 (b:V (K:=K) n)(c eps:K):
 restrictedTest Psi x t b c eps x=Psi x t-t:=by
 have he:sub x x=zeroV:=by funext i;unfold sub zeroV;grind
 unfold restrictedTest verticalShift
 rw[he,dot_zero]
 grind
theorem restriction_touches {n:Nat}(Psi:V (K:=K) n→K→K)(u:V (K:=K) n→K)
 (x:V (K:=K) n)(t rho:K)(b:V (K:=K) n)(c eps:K)
 (hR:0<rho)(hc:0≤c)(heps:0<eps)
 (h0:u x+t=Psi x t)
 (hTouch:∀y s,(∀i,Bound rho (y i-x i))→Bound rho (s-t)→u y+s≤Psi y s):
 ∃r,0<r∧restrictedTest Psi x t b c eps x=u x∧
     ∀y,(∀i,Bound r (y i-x i))→u y≤restrictedTest Psi x t b c eps y:=by
 obtain ⟨B,hB,hb⟩:=finite_coordinate_bound b
 have hD:0<c+eps:=by grind
 have hInv:0<(c+eps)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hD
 let M:K:=(n:K)*B*(c+eps)⁻¹
 have hM:0≤M:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hB) (by grind)
 have hM1:0<1+M:=by grind
 let r:=rho*(1+M)⁻¹
 have hi:0<(1+M)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hM1
 have hr:0<r:=OrderedRing.mul_pos hR hi
 have hcan:(1+M)*(1+M)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have he:(1+M)*r=rho:=by unfold r;grind
 have hMr:=OrderedRing.mul_nonneg hM (show 0≤r by grind)
 have hrR:r≤rho:=by grind
 have hMR:M*r≤rho:=by grind
 refine ⟨r,hr,?_,?_⟩
 · rw[restriction_center];grind
 · intro y hy
   have hY:∀i,Bound rho (y i-x i):=by
     intro i;have h:=hy i;unfold Bound at *;grind
   let s:=verticalShift b c eps (sub y x)
   have hDot:=dot_box_bound b (sub y x) B r hB (by grind) hb (fun i=>hy i)
   have hLo:=OrderedRing.mul_le_mul_of_nonneg_right hDot.1 (show 0≤(c+eps)⁻¹ by grind)
   have hHi:=OrderedRing.mul_le_mul_of_nonneg_right hDot.2 (show 0≤(c+eps)⁻¹ by grind)
   have hSB:Bound rho s:=by
     unfold Bound
     unfold s verticalShift
     unfold M at hMR
     grind
   have hST:Bound rho ((t+s)-t):=by unfold Bound at *;grind
   have hU:=hTouch y (t+s) hY hST
   have hhalf:0≤(2:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
   have hh:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤eps by grind) hhalf) (square_nonnegative s)
   unfold restrictedTest
   change u y≤Psi y (t+s)-(t+s)+eps*(2:K)⁻¹*(s*s)
   grind
-- Literal quadratic Taylor model substitution, including the mixed block.
theorem restricted_quadratic_schur {n:Nat}(A:Fin n→Fin n→K)(b h:V (K:=K) n)(c eps:K)
 (hc:0≤c)(heps:0<eps):
 let s:=verticalShift b c eps h
 blockQuad A b h c s+eps*s*s=quad (schur A b c eps) h:=by
 dsimp [verticalShift]
 rw[quad_schur]
 unfold blockQuad
 have hcan:(c+eps)*(c+eps)⁻¹=1:=Field.mul_inv_cancel (by grind)
 grind

-- Directional second-order Taylor jet: explicit small-error predicate over
-- the ordered field, not a claim to have formalized real smoothness.
def Taylor2 (F:K→K)(base slope curvature:K):Prop:=
 ∀eta,0<eta→∃rho,0<rho∧∀t,Bound rho t→
   Bound (eta*(t*t)) (F t-(base+slope*t+(2:K)⁻¹*curvature*(t*t)))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem restricted_shift_linear {n:Nat}(b:V (K:=K) n)(c eps:K)(v:V (K:=K) n)(τ:K):
 verticalShift b c eps (scale τ v)=τ*verticalShift b c eps v:=by
 unfold verticalShift
 rw[dot_scale];grind

theorem restricted_directional_taylor {n:Nat}
 (Psi:V (K:=K) n→K→K)(x p:V (K:=K) n)(t:K)
 (A:Fin n→Fin n→K)(b v:V (K:=K) n)(c eps:K)(hc:0≤c)(heps:0<eps)
 (hTaylor:∀w:K,Taylor2 (fun τ=>Psi (addV x (scale τ v)) (t+τ*w))
     (Psi x t) (dot p v+w) (blockQuad A b v c w)):
 Taylor2 (fun τ=>restrictedTest Psi x t b c eps (addV x (scale τ v)))
     (Psi x t-t) (dot p v) (quad (schur A b c eps) v):=by
 let s:=verticalShift b c eps v
 intro eta heta
 obtain ⟨rho,hr,hApprox⟩:=hTaylor s eta heta
 refine ⟨rho,hr,?_⟩
 intro τ hτ
 have hA:=hApprox τ hτ
 have hDisp:sub (addV x (scale τ v)) x=scale τ v:=by
   funext i;unfold sub addV scale;grind
 have hquad:blockQuad A b v c s+eps*s*s=quad (schur A b c eps) v:=
    restricted_quadratic_schur A b v c eps hc heps
 have he:restrictedTest Psi x t b c eps (addV x (scale τ v))-
    (Psi x t-t+dot p v*τ+(2:K)⁻¹*quad (schur A b c eps) v*(τ*τ))=
    Psi (addV x (scale τ v)) (t+τ*s)-
    (Psi x t+(dot p v+s)*τ+(2:K)⁻¹*blockQuad A b v c s*(τ*τ)):=by
   unfold restrictedTest
   rw[hDisp,restricted_shift_linear]
   change Psi (addV x (scale τ v)) (t+τ*s)-(t+τ*s)+
     eps*(2:K)⁻¹*((τ*s)*(τ*s))-
     (Psi x t-t+dot p v*τ+(2:K)⁻¹*quad (schur A b c eps) v*(τ*τ))=_
   rw[←hquad]
   grind
 rw[he]
 exact hA
end SmartLiftedTouch
#print axioms SmartLiftedTouch.positive_small
#print axioms SmartLiftedTouch.slope_from_quadratic
#print axioms SmartLiftedTouch.vertical_slope_one
#print axioms SmartLiftedTouch.vertical_curvature_nonnegative
#print axioms SmartLiftedTouch.horizontal_gradient_bound
#print axioms SmartLiftedTouch.restriction_center
#print axioms SmartLiftedTouch.restriction_touches
#print axioms SmartLiftedTouch.restricted_quadratic_schur

#print axioms SmartLiftedTouch.restricted_shift_linear
#print axioms SmartLiftedTouch.restricted_directional_taylor
